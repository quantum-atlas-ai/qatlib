/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HermitianMap26.Construction.SuccessiveMaps
public import Qatlib.Papers.HermitianMap26.Construction.Basic
public import Mathlib.Data.List.Forall2

@[expose] public section

/-!
# Reusing the measured ancilla across successive maps

[CaiEtAl2026], Figure 1(c,e), measures a single ancilla at a binary node,
records its outcome, and resets it for the next node or stage. The physical
branch is represented on the same data–qubit space throughout. Resetting an
outcome retains its data block and returns the auxiliary register to zero.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Qatlib.Papers.HermitianMap26.Construction

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.DimInstruments.DimTreeExec
open Qatlib.Concepts.KrausCompile.BinaryTree
open Qatlib.Concepts.KrausCompile.Sequential
open Qatlib.Papers.HermitianMap26.Construction

/-- Operators on the shared data register and the one reusable qubit. -/
abbrev DataQubit (d : ℕ) := Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ

/-- The outcome Kraus operator that measures the qubit in the computational basis
and maps the selected basis vector back to zero. -/
def outcomeReset (d : ℕ) (b : Fin 2) : DataQubit d :=
  TensorGate (1 : Operator d) (Matrix.single 0 b 1)

/-- Applying the outcome Kraus operator keeps the selected data block and
returns the same auxiliary register to zero. -/
theorem outcome_reset_block {d : ℕ} (b : Fin 2) (σ : DataQubit d) :
    outcomeReset d b * σ * (outcomeReset d b)ᴴ =
      cleanQubitInput (fun i j => σ (i, b) (j, b)) := by
  ext x y
  obtain ⟨i, a⟩ := x
  obtain ⟨j, c⟩ := y
  have hleft (k : Fin d) (e : Fin 2) :
      (outcomeReset d b * σ) (i, a) (k, e) =
        if a = 0 then σ (i, b) (k, e) else 0 := by
    by_cases ha : a = 0
    · subst a
      fin_cases b <;>
        simp [outcomeReset, TensorGate, Matrix.mul_apply, Matrix.one_apply, Matrix.single,
          Fintype.sum_prod_type]
    · simp [outcomeReset, TensorGate, Matrix.mul_apply, Matrix.one_apply, Matrix.single,
        ha, Ne.symm ha]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hleft]
  by_cases ha : a = 0
  · subst a
    by_cases hc : c = 0
    · subst c
      fin_cases b <;> simp [Matrix.conjTranspose_apply, outcomeReset, TensorGate,
        Matrix.one_apply, Matrix.single, cleanQubitInput, apply_ite]
    · simp [Matrix.conjTranspose_apply, outcomeReset, TensorGate, Matrix.one_apply,
        Matrix.single, cleanQubitInput, hc, Ne.symm hc]
  · simp [cleanQubitInput, ha]

/-- Measuring after the node unitary and resetting the outcome produces a clean-qubit
embedding of the existing unnormalized data branch. -/
theorem measured_and_reset_branch {d : ℕ} (W : DataQubit d) (b : Fin 2) (ρ : Operator d) :
    outcomeReset d b * (W * cleanQubitInput ρ * Wᴴ) * (outcomeReset d b)ᴴ =
      cleanQubitInput (measuredQubitBranch W b ρ) :=
  outcome_reset_block b _

/-- A data-only unitary leaves an already clean auxiliary register clean. -/
private theorem clean_data_conjugation {d : ℕ} (U ρ : Operator d) :
    (TensorGate U (1 : Matrix (Fin 2) (Fin 2) ℂ)) * cleanQubitInput ρ *
        (TensorGate U (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
      cleanQubitInput (U * ρ * Uᴴ) := by
  have hclean (τ : Operator d) :
      cleanQubitInput τ = TensorGate τ (Matrix.single (0 : Fin 2) 0 1) := by
    ext x y
    obtain ⟨i, a⟩ := x
    obtain ⟨j, b⟩ := y
    have hz : ((0 : Fin 2) = a ∧ 0 = b) ↔ (a = 0 ∧ b = 0) := and_congr eq_comm eq_comm
    simp [cleanQubitInput, TensorGate, Matrix.single, hz, mul_ite]
  rw [hclean, hclean, tensorGate_conjTranspose, Matrix.conjTranspose_one,
    tensorGate_mul, one_mul, tensorGate_mul, mul_one]

/-- One step along a physical trajectory, keeping the selected bit at a
measured node. Unitary evidence is carried by each executable step. -/
inductive ReusedQubitStep (d : ℕ) where
  | dataGate (U : Operator d) (unitary : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
  | measuredGate (W : DataQubit d)
      (unitary : W ∈ Matrix.unitaryGroup (Fin d × Fin 2) ℂ) (outcome : Fin 2)

/-- Apply a step without discarding and allocating a new auxiliary register. -/
def ReusedQubitStep.apply {d : ℕ} (step : ReusedQubitStep d) (σ : DataQubit d) : DataQubit d :=
  match step with
  | .dataGate U _ =>
    let lift := TensorGate U (1 : Matrix (Fin 2) (Fin 2) ℂ)
    lift * σ * liftᴴ
  | .measuredGate W _ b => outcomeReset d b * (W * σ * Wᴴ) * (outcomeReset d b)ᴴ

/-- Execute a physical trajectory on the same data and qubit registers. -/
def runReusedQubit {d : ℕ} : List (ReusedQubitStep d) → DataQubit d → DataQubit d
  | [], σ => σ
  | a :: as, σ => runReusedQubit as (a.apply σ)

/-- Every recorded bit is the measured outcome of its physical node. -/
def reusedQubitRecord {d : ℕ} : List (ReusedQubitStep d) → List (ℕ × ℕ)
  | [] => []
  | .dataGate _ _ :: as => reusedQubitRecord as
  | .measuredGate _ _ b :: as => (2, b.val) :: reusedQubitRecord as

/-- Appending physical trajectories passes the joint quantum state directly to
the next trajectory. -/
theorem run_reused_qubit_append {d : ℕ} (as bs : List (ReusedQubitStep d)) (σ : DataQubit d) :
    runReusedQubit (as ++ bs) σ = runReusedQubit bs (runReusedQubit as σ) := by
  induction as generalizing σ with
  | nil => rfl
  | cons a as ih => exact ih (a.apply σ)


/-- A fixed physical binary control tree, using the same joint unitary before
either outcome at a node. -/
inductive ReusedQubitTree (d : ℕ) where
  | halt (U : Operator d) (unitary : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
  | measure (W : DataQubit d) (unitary : W ∈ Matrix.unitaryGroup (Fin d × Fin 2) ℂ)
      (next : Fin 2 → ReusedQubitTree d)

/-- The physical trajectories of a fixed tree, in binary measurement order. -/
def ReusedQubitTree.paths {d : ℕ} : ReusedQubitTree d → List (List (ReusedQubitStep d))
  | .halt U hU => [[.dataGate U hU]]
  | .measure W hW next =>
    (List.ofFn fun b : Fin 2 => (next b).paths.map fun p => .measuredGate W hW b :: p).flatten

/-- A physical trajectory has the same classical record and unnormalized
quantum branch as its logical leaf, and returns the ancilla in state zero. -/
def MatchesLeaf {d : ℕ} (t : Leaf d d) (steps : List (ReusedQubitStep d)) : Prop :=
  reusedQubitRecord steps = t.record ∧
    ∀ ρ : Operator d, runReusedQubit steps (cleanQubitInput ρ) = cleanQubitInput (t.map ρ)

/-- A fixed physical binary tree realizes all the leaves of a single-qubit
program with their exact records and clean output, in the same order. -/
theorem reused_tree_of_program {d : ℕ} {P : Program d d} (h : SingleQubit d P) :
    ∃ Q : ReusedQubitTree d, List.Forall₂ MatchesLeaf (leaves P) Q.paths := by
  induction h with
  | halt T U hU hT =>
    refine ⟨.halt U hU, .cons ⟨rfl, fun ρ => ?_⟩ .nil⟩
    simpa only [runReusedQubit, ReusedQubitStep.apply, hT] using clean_data_conjugation U ρ
  | measure K hK next hnext W hW hbranch ih =>
    choose children hchildren using ih
    let abstractBranch (b : Fin 2) :=
      (leaves (next b)).map fun t =>
        (⟨t.map.comp ((Instrument.ofKraus K hK).branch b),
          (2, b.val) :: t.record, t.measurements + 1⟩ : Leaf d d)
    let physicalBranch (b : Fin 2) :=
      (children b).paths.map fun p => ReusedQubitStep.measuredGate W hW b :: p
    have hb (b : Fin 2) : List.Forall₂ MatchesLeaf (abstractBranch b) (physicalBranch b) := by
      dsimp only [abstractBranch, physicalBranch]
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      apply (hchildren b).imp
      intro t p hp
      obtain ⟨hrec, heval⟩ := hp
      refine ⟨by simp [reusedQubitRecord, hrec], fun ρ => ?_⟩
      change runReusedQubit p (outcomeReset d b * (W * cleanQubitInput ρ * Wᴴ) *
        (outcomeReset d b)ᴴ) = cleanQubitInput (t.map ((Instrument.ofKraus K hK).branch b ρ))
      rw [measured_and_reset_branch, ← hbranch, heval]
    have hl : List.Forall₂ (List.Forall₂ MatchesLeaf) (List.ofFn abstractBranch)
        (List.ofFn physicalBranch) := by
      simpa only [List.ofFn_succ, List.ofFn_zero] using
        List.Forall₂.cons (hb 0) (List.Forall₂.cons (hb ((0 : Fin 1).succ)) List.Forall₂.nil)
    exact ⟨.measure W hW children, List.rel_flatten hl⟩

/-- A designated logical leaf appears in the fixed physical tree. -/
private theorem matching_path_exists {d : ℕ} {ts : List (Leaf d d)}
    {ps : List (List (ReusedQubitStep d))} (h : List.Forall₂ MatchesLeaf ts ps)
    (t : Leaf d d) (ht : t ∈ ts) :
    ∃ p ∈ ps, MatchesLeaf t p := by
  induction h with
  | nil => simp at ht
  | @cons t₀ p₀ ts ps h₀ hrest ih =>
    rcases List.mem_cons.mp ht with he | ht
    · subst t
      exact ⟨p₀, List.mem_cons_self, h₀⟩
    · obtain ⟨p, hp, hmatch⟩ := ih ht
      exact ⟨p, List.mem_cons_of_mem _ hp, hmatch⟩

/-- Adding a clean auxiliary qubit does not change the mass of a data branch. -/
theorem trace_clean_qubit {d : ℕ} (ρ : Operator d) :
    (cleanQubitInput ρ).trace = ρ.trace := by
  simp [Matrix.trace, Matrix.diag, cleanQubitInput, Fintype.sum_prod_type]


/-- A fixed physical tree per source stage implements every history without
allocating a new auxiliary register. For each history the selected stage
trajectories concatenate on one joint register and yield the corresponding
unnormalized branch of the source instrument. -/
theorem reusable_physical_history {d : ℕ} (inputs : List (StageInput d)) (hd : 0 < d) :
    ∃ trees : List (ReusedQubitTree d), trees.length = inputs.length ∧
      ∀ h : Hist (physicalStages inputs hd),
        ∃ words : List (List (ReusedQubitStep d)),
          List.Forall₂ (fun q w => w ∈ q.paths) trees words ∧
          ∀ ρ : Operator d, runReusedQubit words.flatten (cleanQubitInput ρ) =
            cleanQubitInput ((jointInstrument (physicalStages inputs hd)).branch h ρ) := by
  induction inputs with
  | nil =>
    refine ⟨[], rfl, fun _ => ⟨[], .nil, fun ρ => ?_⟩⟩
    change cleanQubitInput ρ = cleanQubitInput ((1 : Operator d) * ρ * (1 : Operator d)ᴴ)
    simp
  | cons s tail ih =>
    obtain ⟨tree, htree⟩ := reused_tree_of_program (s.data.compiled_binary_tree_circuit hd)
    obtain ⟨trees, hlen, htrees⟩ := ih
    refine ⟨tree :: trees, by simp [hlen], fun h => ?_⟩
    obtain ⟨t, ht, htmap⟩ := compileFamily_original s.data.compiledFamily
      (s.data.compiledFamily_complete hd) h.1
    obtain ⟨head, hm, _, hhead⟩ := matching_path_exists htree t ht
    obtain ⟨rest, hrest, hrun⟩ := htrees h.2
    refine ⟨head :: rest, .cons hm hrest, fun ρ => ?_⟩
    rw [List.flatten_cons, run_reused_qubit_append, hhead, htmap, hrun]
    rw [show (jointInstrument (physicalStages (s :: tail) hd)).branch h ρ =
        ((Instrument.ofKraus (s.data.asStage hd).K (s.data.asStage hd).complete).seq
          (jointInstrument (physicalStages tail hd))).branch h ρ from
      jointInstrument_cons_branch (s.data.asStage hd) (physicalStages tail hd) h ρ]
    rfl

end Qatlib.Papers.HermitianMap26.Construction
