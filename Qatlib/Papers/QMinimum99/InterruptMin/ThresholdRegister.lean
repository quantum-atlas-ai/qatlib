/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.AmplitudeSearch.InterruptMin.ClockMinimumExecutor
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.LocalCapability
public import Qatlib.Concepts.Linear.Spectrum.SpectralFilter.PhaseReadout.PhaseEstimation
public import Qatlib.Concepts.Search.Amplitude.AmplitudeSearch.InterruptMin.InterruptedCallLawsAqua
import Mathlib.Tactic

/-!
# Held threshold during an interrupted search

[DurrHoyer1996], §2 p. 1, steps 2(a)–2(c). The threshold is stored in a second
index register. Each bit-oracle query compares the address against the
currently stored threshold, without knowing that threshold at compile time.
The marginal measurement on the first index agrees with the source clock
at every query prefix. A bit ancilla implements phase kickback.
-/

@[expose] public section

namespace Qatlib.Papers.QMinimum99

open Matrix Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.AmplitudeSearch.InterruptMin Qatlib.Concepts.AmplitudeSearch.Amplification
open scoped Classical BigOperators ENNReal

variable {N : ℕ} {α : Type} [LinearOrder α]

/-- A single reversible oracle, simultaneously block-diagonal over the
threshold register and flipping the ancilla for strict improvements. -/
noncomputable def thresholdGate (T : Fin N → α) :
    Matrix ((Fin N × Bool) × Fin N) ((Fin N × Bool) × Fin N) ℂ :=
  blockDiagonal (fun y => BitOracleOn fun x => decide (T x < T y))

/-- The coherent comparison is unitary on the whole space, including
superpositions of different thresholds. -/
theorem threshold_unitary (T : Fin N → α) :
    thresholdGate T ∈ Matrix.unitaryGroup ((Fin N × Bool) × Fin N) ℂ := by
  let B := fun y : Fin N => BitOracleOn (fun i => decide (T i < T y))
  have h : (fun y : Fin N => (B y)ᴴ * B y) = 1 := by
    funext y
    exact Matrix.mem_unitaryGroup_iff'.mp (bitOracleOn_unitary _)
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  change (blockDiagonal B)ᴴ * blockDiagonal B = 1
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, h, blockDiagonal_one]

private theorem block_on_ket {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (B : Y → Matrix X X ℂ) (ψ : QState X) (y : Y) :
    ApplyGate (blockDiagonal B) (TensorState ψ (Ket y)) =
      TensorState (ApplyGate (B y) ψ) (Ket y) := by
  funext ⟨x,z⟩
  simp only [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply',
    TensorState, Qatlib.Foundations.PureStateMath.Ket, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : z = y
  · subst z
    simp
  · simp [h]

/-- On each basis outcome, the comparison toggles only the answer bit,
preserving the address and held threshold even in the presence of ties. -/
theorem threshold_basis (T : Fin N → α) (i y : Fin N) (b : Bool) :
    ApplyGate (thresholdGate T) (Ket ((i,b),y)) = Ket ((i,b ^^ decide (T i < T y)),y) := by
  rw [← tensorState_ket_ket, thresholdGate, block_on_ket, applyGate_bitOracleOn_ket,
    tensorState_ket_ket]

/-- All prefixes of the same compiled word preserve the threshold as a
basis register and implement the corresponding fixed-threshold search word. -/
theorem held_word_runs (T : Fin N → α) (y : Fin N) (w : Circuit (Fin N × Bool))
    (ψ : QState (Fin N × Bool)) :
    Run (thresholdGate T) (LiftCircuitTo (Fin N) w) (TensorState ψ (Ket y)) =
      TensorState (Run (BitOracleOn (fun x => decide (T x < T y))) w ψ) (Ket y) := by
  induction w generalizing ψ with
  | nil => rfl
  | cons s w ih =>
    cases s with
    | gate U => simp only [liftCircuitTo_gate, Run, applyGate_tensorGate, applyGate_one, ih]
    | query =>
      simp only [liftCircuitTo_query, Run, thresholdGate, block_on_ket]
      exact ih _

/-- Concrete unitary preparation of the two source registers and one
kickback ancilla for arbitrary finite N. The N-point Fourier transform is
used here as a preparation macro; its synthesis cost is separate. -/
theorem initialize_registers (hN : 0 < N) (y : Fin N) :
    ApplyGate (TensorGate (TensorGate (Qatlib.Concepts.SpectralFilter.PhaseReadout.QFTMatrix N)
      Hadamard) (1 : Matrix (Fin N) (Fin N) ℂ)) (Ket (((⟨0,hN⟩ : Fin N),true),y)) =
      TensorState (WithMinus (Uniform (Fin N))) (Ket y) := by
  rw [← tensorState_ket_ket, ← tensorState_ket_ket, applyGate_tensorGate,
    applyGate_tensorGate, applyGate_hadamard_ket_true, applyGate_one,
    Qatlib.Concepts.SpectralFilter.PhaseReadout.qftMatrix_ket_zero]
  have hu : (fun _ : Fin N => ((Real.sqrt (N : ℝ) : ℂ))⁻¹) = Uniform (Fin N) := by
    funext i
    change _ = ((Real.sqrt (Fintype.card (Fin N)) : ℂ))⁻¹
    rw [Fintype.card_fin]
  rw [hu]

/-- First-index Born mass for the circuit stopped at r comparison queries
of a planned j-iteration attempt. Initialization uses the uniform address
and the supplied basis threshold. -/
noncomputable def heldIndexMass (T : Fin N → α) (y : Fin N) (j r : ℕ) (i : Fin N) : ℝ :=
  MeasureProb
    (Run (thresholdGate T) (LiftCircuitTo (Fin N) (queryPrefix (LiftCircuit (SearchCircuit (Fin N) j)) r))
      (TensorState (WithMinus (Uniform (Fin N))) (Ket y)))
    (({i} ×ˢ (Finset.univ : Finset Bool)) ×ˢ (Finset.univ : Finset (Fin N)))

/-- The measured first-index event has exactly the source executor's
partial-observation mass, for any budget (including a zero-query prefix). -/
theorem held_index_mass_eq (T : Fin N → α) (y : Fin N) (j r : ℕ) (i : Fin N) :
    heldIndexMass T y j r i = partialObsMass (strictMarked T y) j r i := by
  rw [heldIndexMass, held_word_runs, measureProb_tensorState_left (normalized_ket y)]
  simp [partialObsMass, partialState, strictMarked]

/-- Lifting to the threshold register charges exactly min(j,r) comparison
queries to the stopped word. The classical update is outside the source clock. -/
theorem held_prefix_queries (hN : 0 < N) (j r : ℕ) :
    QueryCount (LiftCircuitTo (Fin N) (queryPrefix (LiftCircuit (SearchCircuit (Fin N) j)) r)) =
      min j r := by
  rw [queryCount_liftCircuitTo, queryPrefix_queryCount, queryCount_liftCircuit,
    (search_circuit_laws (by simpa using hN) (∅ : Finset (Fin N)) j).1]

/-- A fresh postmeasurement call on the classical candidate uses one
additional coherent comparison. The completed search word itself uses j. -/
theorem checked_word_cost (hN : 0 < N) (j : ℕ) :
    let w := LiftCircuitTo (Fin N) (queryPrefix (LiftCircuit (SearchCircuit (Fin N) j)) j)
    QueryCount w = j ∧ QueryCount (w ++ [Step.query]) = j + 1 := by
  have hc := held_prefix_queries hN j j
  rw [min_self] at hc
  exact ⟨hc, by rw [queryCount_append, hc]; rfl⟩

/-- The completed two-register attempt has the source Grover first-index
mass before the classical strict comparison. -/
theorem completed_index_mass (T : Fin N → α) (hN : 0 < N) (y : Fin N) (j : ℕ) (i : Fin N) :
    heldIndexMass T y j j i = BornProb (SearchState (strictMarked T y) j) i := by
  let A := strictMarked T y
  have hc := (search_circuit_laws (by simpa using hN) A j).1
  rw [held_index_mass_eq, partialObsMass, partialState, queryPrefix_eq_self _ _ (by
    rw [queryCount_liftCircuit]; exact hc.le)]
  rw [(search_bit_oracle_compile_phase _ _ _).2.2 {i}, MeasureProb, Finset.sum_singleton]
  rfl

/-- The two-register circuit's completed outcome distribution, including
classical rejection, at a uniformly sampled iteration count. -/
noncomputable def heldAttemptRow (T : Fin N → α) (y : Fin N) (m : ℕ)
    (x : Fin m × Option (Fin N)) : ℝ :=
  (match x.2 with
    | some i => if T i < T y then heldIndexMass T y x.1.val x.1.val i else 0
    | none => 1 - ∑ i ∈ strictMarked T y, heldIndexMass T y x.1.val x.1.val i) / m

/-- Accepted and rejected outcomes of the completed physical readout are
exactly the normalized row weights used by the source clock. -/
theorem held_attempt_eq (T : Fin N → α) (hN : 0 < N) (y : Fin N) (m : ℕ)
    (x : Fin m × Option (Fin N)) : heldAttemptRow T y m x = AttemptMass (strictMarked T y) m x := by
  obtain ⟨j,o⟩ := x
  have hs := search_checked_attempt (by simpa using hN) (strictMarked T y) j.val
  cases o with
  | none => simp only [heldAttemptRow, AttemptMass, completed_index_mass T hN, hs.2.2.1, MeasureProb]
  | some i =>
    simp only [heldAttemptRow, AttemptMass, completed_index_mass T hN, hs.2.1 i]
    simp [strictMarked]

/-- Normalized PMF obtained by measuring the first index of the actual
circuit with threshold y and at most r available comparison queries. -/
noncomputable def heldIndexPMF (T : Fin N → α) (hN : 0 < N) (y : Fin N) (j r : ℕ) :
    PMF (Fin N) :=
  pmfOfRealMass (heldIndexMass T y j r)
    (fun i => by rw [held_index_mass_eq]; exact partialObsMass_nonneg _ _ _ _)
    (by
      rw [show heldIndexMass T y j r = partialObsMass (strictMarked T y) j r from
        funext (held_index_mass_eq T y j r)]
      exact partialObsMass_sum_one (by simpa using hN) _ _ _)

/-- The source partial-observation law and the held-register measurement
coincide as distributions, including the first measurement on timeout. -/
theorem held_pmf_eq (T : Fin N → α) (hN : 0 < N) (y : Fin N) (j r : ℕ) :
    heldIndexPMF T hN y j r =
      partialObsPMF (by simpa using hN) (strictMarked T y) j r := by
  apply PMF.ext
  intro i
  simp [heldIndexPMF, partialObsPMF, held_index_mass_eq]

end Qatlib.Papers.QMinimum99
