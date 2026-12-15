/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.FactorialTaylor.FactorialTaylorSimulation
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm
public import Qatlib.Concepts.Information.States.UnbiasedBases.ThreeBasis.CliffordTWords
import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.AncillaErrorLaws
import Mathlib.Tactic

/-!
# Taylor segment workspace error and the rotation synthesis ledger

For the actual scale-two Taylor PREPARE–SELECT word and its amplified continuation, the
factorial tail gives an operator-norm bound from the clean input frame to the entire
workspace. A full-workspace synthesis error is added for the supplied placed Clifford+T
rotation words. The T-count is measured from those words, counting both T and T⁻¹.
Nonrotation instructions are supplied unchanged. See [BerryEtAl2015Taylor], Eqs. (15) and
(23) ([source](https://arxiv.org/abs/1412.4687v1)).
-/

@[expose] public noncomputable section

namespace Qatlib.Papers.TruncTaylor14.RotationLedger

open Matrix
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.FactorialTaylor
open Qatlib.Concepts.CoherentSim.TaylorEncoding Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator BigOperators

/-- The register index of one coherent Taylor segment. -/
abbrev Workspace (J I : Type) (K : ℕ) := TaylorWordLabel J K × (Bool × (J × I))

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

/-- A single Taylor word with the actual three-invocation coherent amplification. -/
def segment (h : J → ℝ) (j₀ : J) (τ : ℝ) (K : ℕ) : List (AdjointStep (Workspace J I K)) :=
  substituteAdjointCircuit (taylorLCUWord h j₀ τ K) (coherentOAAWord (taylorFrame j₀ K))

/-- The full-output operator-norm error obtained by amplifying the factorial tail. -/
def segmentBudget (K : ℕ) : ℝ := Real.sqrt (2 * coherentOAAError (2 / ((K + 1).factorial : ℝ)))

/-- The actual segment has the factorial-tail error in Euclidean operator norm. The input is
framed, and the difference includes all output workspace components, including leakage. -/
theorem segment_workspace_error (h : J → ℝ) (U : J → Matrix I I ℂ) (j₀ : J) (τ : ℝ) (K : ℕ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup I ℂ)
    (hH : (∑ j, (h j : ℂ) • U j).IsHermitian)
    (hτ : (∑ j, |h j|) * |τ| ≤ 1 / 2) :
    ‖(evaluate (taylorQuery U K) (segment h j₀ τ K) * taylorFrame j₀ K -
      taylorFrame j₀ K * hamiltonianEvolution (∑ j, (h j : ℂ) • U j) τ :
      Matrix (Workspace J I K) I ℂ)‖ ≤ segmentBudget K := by
  let V := hamiltonianEvolution (∑ j, (h j : ℂ) • U j) τ
  let R := taylorFrame (I := I) j₀ K
  let body := taylorLCUWord (I := I) h j₀ τ K
  let O := taylorQuery U K
  let ε : ℝ := 2 / ((K + 1).factorial : ℝ)
  have hV : V ∈ Matrix.unitaryGroup I ℂ := hamiltonianEvolution_unitary hH _
  have hb := (taylor_lcu_actual_prepare_select_and_counts (I := I) h j₀ τ K hτ).2.1
  have hO := taylorQuery_unitary U hU K
  have henc : BlockEncoding V (evaluate O body) R R 2 ε := by
    refine ⟨hb.evaluate_unitary hO, taylorFrame_isIsometry j₀ K,
      taylorFrame_isIsometry j₀ K, by norm_num, by dsimp [ε]; positivity, ?_⟩
    dsimp only [O, body, R, V]
    rw [taylor_actual_lcu_corner_polynomial h U j₀ τ K hU hτ,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    norm_num
    rw [norm_sub_rev]
    exact factorialTaylor_matrix_remainder_of_unitary h U τ K hU hτ
  have hsem := (coherent_oaa_expanded_subroutine O body R hb henc.right_isometry).1
  change ‖(evaluate O (substituteAdjointCircuit body (coherentOAAWord R)) * R - R * V :
    Matrix (Workspace J I K) I ℂ)‖ ≤ _
  rw [hsem]
  apply l2_opNorm_le_of_mulVec_le (Real.sqrt_nonneg _) _
  intro ψ
  simpa only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, segmentBudget, ε] using
    coherent_oaa_clean_workspace_error V (evaluate O body) R ε hV henc ψ

/-- On the full workspace, the same defect bound holds after projecting the input onto the
clean frame. Multiplication by the frame adjoint makes the defect a square workspace operator. -/
theorem projected_workspace_error (h : J → ℝ) (U : J → Matrix I I ℂ) (j₀ : J) (τ : ℝ) (K : ℕ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup I ℂ)
    (hH : (∑ j, (h j : ℂ) • U j).IsHermitian)
    (hτ : (∑ j, |h j|) * |τ| ≤ 1 / 2) :
    ‖((evaluate (taylorQuery U K) (segment h j₀ τ K) * taylorFrame j₀ K -
      taylorFrame j₀ K * hamiltonianEvolution (∑ j, (h j : ℂ) • U j) τ :
      Matrix (Workspace J I K) I ℂ) * (taylorFrame (I := I) j₀ K)ᴴ :
      Matrix (Workspace J I K) (Workspace J I K) ℂ)‖ ≤ segmentBudget K := by
  have hframe : ‖(taylorFrame (I := I) j₀ K)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact Qatlib.Concepts.BlockEncoding.EncodingCore.isometry_norm_le (taylorFrame_isIsometry j₀ K)
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hframe).trans
      (segment_workspace_error h U j₀ τ K hU hH hτ))

/-- T and its inverse each consume one unit. The Hadamard letter is free in this ledger. -/
def rotationTCount (word : List (Fin 3)) : ℕ := (word.filter fun letter => letter != 0).length

/-- T-count adds under concatenation of Clifford+T rotation words. -/
theorem rotation_t_count_append (u v : List (Fin 3)) :
    rotationTCount (u ++ v) = rotationTCount u + rotationTCount v := by
  simp [rotationTCount, List.filter_append]

variable {H : Type} [Fintype H] [DecidableEq H]

/-- The implementation of one full-workspace instruction. Rotation instructions carry the
actual finite word and its placement, with the certified local error after placement. -/
inductive Instruction (H : Type) [Fintype H] [DecidableEq H] where
  | fixed (gate : Matrix H H ℂ) (unitary : gate ∈ Matrix.unitaryGroup H ℂ)
  | rotation (gate : Matrix H H ℂ) (word : List (Fin 3))
      (place : Matrix (Fin 2) (Fin 2) ℂ → Matrix H H ℂ)
      (targetUnitary : gate ∈ Matrix.unitaryGroup H ℂ)
      (compiledUnitary : place (ctEval word) ∈ Matrix.unitaryGroup H ℂ)
      (budget : ℝ) (accuracy : ‖place (ctEval word) - gate‖ ≤ budget)

/-- The exact target of an instruction. -/
def Instruction.target : Instruction H → Matrix H H ℂ
  | .fixed gate _ | .rotation gate .. => gate

/-- The implemented full-workspace matrix, including the actual word evaluation. -/
def Instruction.compiled : Instruction H → Matrix H H ℂ
  | .fixed gate _ => gate
  | .rotation _ word place .. => place (ctEval word)

/-- The local rotation error. A fixed instruction introduces no synthesis error. -/
def Instruction.errorBudget : Instruction H → ℝ
  | .fixed .. => 0
  | .rotation _ _ _ _ _ budget _ => budget

/-- The number of paid T letters in this instruction's rotation word. -/
def Instruction.tCount : Instruction H → ℕ
  | .fixed .. => 0
  | .rotation _ word .. => rotationTCount word

/-- The full-workspace compiled segment is the ordered product of the placed instructions. -/
def compiledProduct (xs : List (Instruction H)) : Matrix H H ℂ := (xs.map Instruction.compiled).prod

/-- The ledger counts precisely the T letters in the rotation words actually used. -/
def segmentTCount (xs : List (Instruction H)) : ℕ := (xs.map Instruction.tCount).sum

/-- The T-count is additive across adjoining pieces of the instruction schedule. -/
theorem segment_t_count_append (xs ys : List (Instruction H)) :
    segmentTCount (xs ++ ys) = segmentTCount xs + segmentTCount ys := by
  simp [segmentTCount]

/-- Comparing the implemented and exact ordered products incurs the sum of local errors on
the full workspace. -/
theorem compiled_product_error (xs : List (Instruction H)) :
    ‖compiledProduct xs - (xs.map Instruction.target).prod‖ ≤ (xs.map Instruction.errorBudget).sum := by
  have hcompiled : ∀ x ∈ xs, ‖Instruction.compiled x‖ ≤ 1 := by
    intro x _
    cases x with
    | fixed _ hu => exact l2_norm_unitary_le_one hu
    | rotation _ _ _ _ hu _ _ => exact l2_norm_unitary_le_one hu
  have htarget : ∀ x ∈ xs, ‖Instruction.target x‖ ≤ 1 := by
    intro x _
    cases x with
    | fixed _ hu => exact l2_norm_unitary_le_one hu
    | rotation _ _ _ hu _ _ _ => exact l2_norm_unitary_le_one hu
  refine (l2_norm_list_map_prod_sub_prod_le xs Instruction.compiled Instruction.target
    hcompiled htarget).trans ?_
  clear hcompiled htarget
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    refine add_le_add ?_ ih
    cases x with
    | fixed => simp [Instruction.compiled, Instruction.target, Instruction.errorBudget]
    | rotation _ _ _ _ _ _ accuracy => exact accuracy

/-- A full-workspace compilation error adds to the actual Taylor segment's factorial bound.
The implemented piece can be any placed instruction list targeting the actual amplified word. -/
theorem synthesized_segment_workspace_error (h : J → ℝ) (U : J → Matrix I I ℂ)
    (j₀ : J) (τ : ℝ) (K : ℕ) (hU : ∀ j, U j ∈ Matrix.unitaryGroup I ℂ)
    (hH : (∑ j, (h j : ℂ) • U j).IsHermitian)
    (hτ : (∑ j, |h j|) * |τ| ≤ 1 / 2) (xs : List (Instruction (Workspace J I K)))
    (htarget : (xs.map Instruction.target).prod = evaluate (taylorQuery U K) (segment h j₀ τ K)) :
    ‖(compiledProduct xs * taylorFrame j₀ K -
      taylorFrame j₀ K * hamiltonianEvolution (∑ j, (h j : ℂ) • U j) τ :
      Matrix (Workspace J I K) I ℂ)‖ ≤
      segmentBudget K + (xs.map Instruction.errorBudget).sum * ‖taylorFrame (I := I) j₀ K‖ := by
  let A := evaluate (taylorQuery U K) (segment h j₀ τ K)
  let R := taylorFrame (I := I) j₀ K
  let V := hamiltonianEvolution (∑ j, (h j : ℂ) • U j) τ
  have herr := compiled_product_error xs
  rw [htarget] at herr
  change ‖(compiledProduct xs * R - R * V : Matrix (Workspace J I K) I ℂ)‖ ≤ _
  have hdecomp : compiledProduct xs * R - R * V = (A * R - R * V) + (compiledProduct xs - A) * R := by
    rw [Matrix.sub_mul]
    abel
  rw [hdecomp]
  exact (norm_add_le _ _).trans (add_le_add (segment_workspace_error h U j₀ τ K hU hH hτ)
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right herr (norm_nonneg _))))

end Qatlib.Papers.TruncTaylor14.RotationLedger
