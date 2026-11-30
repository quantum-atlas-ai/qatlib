/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# Finite variational feedback

An optimizer run starts at a supplied point and takes finitely many updates. Each update
receives a batch of observations from explicit probes. The classical state can carry momentum,
and the probe, observation and update maps can be conditioned on a fixed realization of noise
or random coins. A finite family of runs represents restarts or hyperparameter trials, with
potentially different update and probe budgets. The family is ranked by measured checkpoint
scores, with no assumption that these equal the true objective. The accounting uses one
nonnegative additive work unit at a time and records total work across all trials.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Concepts.VariationalOpt.OptimizerModel

/-- Real angle coordinates with their Euclidean norm, before any periodic identification. -/
abbrev Angles (ι : Type*) := EuclideanSpace ℝ ι

/-- Fixed coordinates and active coordinates occupy disjoint parts of the ansatz. -/
def assembleAngles {ι κ : Type*} (fixed : Angles ι) (active : Angles κ) : Angles (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim fixed active)

/-- Varying the active angles keeps every fixed coordinate equal to its supplied value. -/
theorem assemble_angles_fixed {ι κ : Type*} (fixed : Angles ι) (active : Angles κ) (i : ι) :
    assembleAngles fixed active (Sum.inl i) = fixed i := rfl

/-- The active coordinates of the assembled parameter vector are exactly the supplied angles. -/
theorem assemble_angles_active {ι κ : Type*} (fixed : Angles ι) (active : Angles κ) (i : κ) :
    assembleAngles fixed active (Sum.inr i) = active i := rfl

/-- Inserting the same fixed coordinates before and after an update preserves the Euclidean
distance between the two active angle vectors. -/
theorem assemble_angles_dist {ι κ : Type*} [Fintype ι] [Fintype κ]
    (fixed : Angles ι) (a b : Angles κ) :
    dist (assembleAngles fixed a) (assembleAngles fixed b) = dist a b := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq a b, Fintype.sum_sum_type]
  simp [assemble_angles_fixed, assemble_angles_active]

/-- One optimization trial. The update map gets feedback only through its supplied batch.
`review` is the score used for checkpoint selection, including the initial checkpoint. -/
structure Trial (A S : Type*) where
  initial : A
  updates : ℕ
  probesPerUpdate : ℕ
  initialState : A → S
  angles : S → A
  angles_initialState : ∀ a, angles (initialState a) = a
  probe : ℕ → S → Fin probesPerUpdate → A
  observe : ℕ → Fin probesPerUpdate → A → ℝ
  advance : ℕ → S → (Fin probesPerUpdate → ℝ) → S
  review : A → ℝ

namespace Trial

variable {A S : Type*}

/-- The realized classical state after a given number of updates. -/
def state (run : Trial A S) : ℕ → S
  | 0 => run.initialState run.initial
  | t + 1 =>
    let previous := run.state t
    run.advance t previous (fun j => run.observe t j (run.probe t previous j))

/-- A checkpoint index ranges from initialization through the last budgeted update. -/
def checkpoint (run : Trial A S) (t : Fin (run.updates + 1)) : A :=
  run.angles (run.state t)

/-- The initial checkpoint has the supplied starting angles, including for a zero-update run. -/
theorem checkpoint_zero (run : Trial A S) : run.checkpoint 0 = run.initial :=
  run.angles_initialState _

/-- Exact scheduled work for one trial with uniform charges per probe, update and review.
An update charge covers classical work outside the probes, and setup is charged once. -/
def work (run : Trial A S) (setup probeCharge updateCharge reviewCharge : ℕ) : ℕ :=
  setup + run.updates * (run.probesPerUpdate * probeCharge + updateCharge) +
    (run.updates + 1) * reviewCharge

end Trial

section Campaign

variable {ι A S : Type*} [Fintype ι] [Nonempty ι]

/-- An admissible candidate specifies a trial and one of its budgeted checkpoints. -/
abbrev Candidate (runs : ι → Trial A S) := Σ i, Fin ((runs i).updates + 1)

variable (runs : ι → Trial A S)

/-- The score recorded for a candidate at its checkpoint. -/
def candidateScore (c : Candidate runs) : ℝ :=
  (runs c.1).review ((runs c.1).checkpoint c.2)

/-- A nonempty campaign has at least one checkpoint of minimum recorded score. -/
theorem exists_minimum_score : ∃ c : Candidate runs,
    ∀ d, candidateScore runs c ≤ candidateScore runs d := by
  classical
  let : Nonempty (Candidate runs) := Nonempty.map (fun i : ι => (⟨i, 0⟩ : Candidate runs))
    inferInstance
  exact Finite.exists_min (candidateScore runs)

/-- Select a checkpoint of least reported score among all trials. Ties may return any minimizer. -/
noncomputable def selectCheckpoint : Candidate runs := (exists_minimum_score runs).choose

/-- The selected checkpoint scores no worse than any evaluated checkpoint in any trial. -/
theorem selected_score_le (c : Candidate runs) :
    candidateScore runs (selectCheckpoint runs) ≤ candidateScore runs c :=
  (exists_minimum_score runs).choose_spec c

/-- The angles returned by training, with the winning trial retained by `selectCheckpoint`. -/
noncomputable def returnedAngles : A :=
  (runs (selectCheckpoint runs).1).checkpoint (selectCheckpoint runs).2

/-- Uniformly accurate review scores give a `2 * ε` guarantee against every evaluated
checkpoint in true objective value. The approximation budget is shared across all trials. -/
theorem returned_objective_le (objective : A → ℝ) (ε : ℝ)
    (haccuracy : ∀ c : Candidate runs,
      |candidateScore runs c - objective ((runs c.1).checkpoint c.2)| ≤ ε)
    (c : Candidate runs) :
    objective (returnedAngles runs) ≤ objective ((runs c.1).checkpoint c.2) + 2 * ε := by
  have hselected := (abs_le.mp (haccuracy (selectCheckpoint runs))).1
  have hc := (abs_le.mp (haccuracy c)).2
  have hscore := selected_score_le runs c
  unfold returnedAngles
  linarith

end Campaign

section Work

variable {ι A S : Type*} [Fintype ι]

/-- Total training work charges every trial, any offline tuning performed separately, and
the work of choosing among the reported checkpoints. Parallel trials still add work. -/
def trainingWork (runs : ι → Trial A S) (offlineTuning selection : ℕ)
    (setup : ι → ℕ) (probeCharge updateCharge reviewCharge : ℕ) : ℕ :=
  offlineTuning + selection + ∑ i, (runs i).work (setup i) probeCharge updateCharge reviewCharge

/-- A uniform bound on updates and probes per update gives a work bound linear in the number
of trials. Offline tuning and selection remain separate additive charges. -/
theorem training_work_le (runs : ι → Trial A S) (offlineTuning selection : ℕ)
    (setup : ι → ℕ) (probeCharge updateCharge reviewCharge budget batch : ℕ)
    (hbudget : ∀ i, (runs i).updates ≤ budget)
    (hbatch : ∀ i, (runs i).probesPerUpdate ≤ batch) :
    trainingWork runs offlineTuning selection setup probeCharge updateCharge reviewCharge ≤
      offlineTuning + selection + (∑ i, setup i) + Fintype.card ι *
        (budget * (batch * probeCharge + updateCharge) + (budget + 1) * reviewCharge) := by
  unfold trainingWork
  rw [add_assoc (offlineTuning + selection)]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ i, (setup i + (budget * (batch * probeCharge + updateCharge) +
        (budget + 1) * reviewCharge)) := by
      apply Finset.sum_le_sum
      intro i _
      unfold Trial.work
      rw [add_assoc]
      exact Nat.add_le_add_left (Nat.add_le_add
        (Nat.mul_le_mul (hbudget i) (Nat.add_le_add_right
          (Nat.mul_le_mul_right probeCharge (hbatch i)) updateCharge))
        (Nat.mul_le_mul_right reviewCharge (Nat.add_le_add_right (hbudget i) 1))) (setup i)
    _ = _ := by simp [Finset.sum_add_distrib]

end Work

/-- Replay specializes a circuit family to the returned parameters. The output can be a
logical word, a unitary matrix or any other representation used by the consumer. -/
def replay {A C : Type*} (circuit : A → C) (returned : A) : C := circuit returned

/-- Full work for training followed by repeated use of one fixed circuit. The per-use cost
is measured on the specialized circuit, so it may depend on the actual returned angles. -/
def trainingAndReplayWork {A C : Type*} (train : ℕ) (circuit : A → C) (cost : C → ℕ)
    (returned : A) (uses : ℕ) : ℕ :=
  train + uses * cost (replay circuit returned)

/-- Subtracting the training work recovers exactly the work of the fixed-circuit uses. -/
theorem training_and_replay_work_sub_training {A C : Type*} (train : ℕ) (circuit : A → C)
    (cost : C → ℕ) (returned : A) (uses : ℕ) :
    trainingAndReplayWork train circuit cost returned uses - train =
      uses * cost (replay circuit returned) := by
  simp [trainingAndReplayWork]

end Qatlib.Concepts.VariationalOpt.OptimizerModel
