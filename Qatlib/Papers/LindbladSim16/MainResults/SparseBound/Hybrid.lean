/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseBound.Magnitude

@[expose] public section

/-!
# An input-independent hybrid for coherent row queries

Calls act in reverse list order and may have different address routing.
A common reference run exists even though the null list is not one of
the promised inputs. It is never required to be simulated correctly.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {m q : ℕ}

open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

variable {H : Type} [Fintype H] [DecidableEq H]

/-- Final isometric columns for one of the promised inputs. -/
def run (V : Matrix H (Fin 2) ℂ) (j : Fin m) (b : Bool) :
    List (Access m H) → Matrix H (Fin 2) ℂ
  | [] => V
  | Q :: L => Q.marked j b * run V j b L

/-- Common all-unmarked reference columns. -/
def reference (V : Matrix H (Fin 2) ℂ) : List (Access m H) → Matrix H (Fin 2) ℂ
  | [] => V
  | Q :: L => Q.base * reference V L

private theorem next_iso {U : Matrix H H ℂ} {V : Matrix H (Fin 2) ℂ}
    (hu : U ∈ Matrix.unitaryGroup _ ℂ) (hv : IsIsometry V) : IsIsometry (U * V) := by
  unfold IsIsometry
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,
    show Uᴴ * U = 1 from hu.1,Matrix.one_mul]
  exact hv

variable {V : Matrix H (Fin 2) ℂ}

theorem run_iso (hv : IsIsometry V) (j : Fin m) (b : Bool) (L : List (Access m H)) :
    IsIsometry (run V j b L) := by
  induction L with
  | nil => exact hv
  | cons Q L ih => exact next_iso (Q.marked_unitary j b) ih

theorem reference_iso (hv : IsIsometry V) (L : List (Access m H)) :
    IsIsometry (reference V L) := by
  induction L with
  | nil => exact hv
  | cons Q L ih => exact next_iso Q.base_unitary ih

theorem increment (Q : Access m H) (j : Fin m) (b : Bool)
    (U V : Matrix H (Fin 2) ℂ) :
    ‖Q.marked j b * U - Q.base * V‖ ≤ ‖U-V‖ + 2*‖Q.part j V‖ := by
  have he : Q.marked j b * U - Q.base * V =
      Q.marked j b * (U-V) + (Q.marked j b - Q.base) * V := by
    rw [Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one (Q.marked_unitary j b))))
    (Q.change j b V))

/-- Total change from the common reference, summed over addresses. -/
theorem hybrid (hv : IsIsometry V) (b : Bool) (L : List (Access m H)) :
    (∑ j, ‖run V j b L - reference V L‖) ≤ 2*L.length * Real.sqrt (2*m) := by
  induction L with
  | nil => simp [run,reference]
  | cons Q L ih =>
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => increment Q j b (run V j b L) (reference V L))).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,List.length_cons,Nat.cast_succ]
    exact (add_le_add ih (mul_le_mul_of_nonneg_left
      (Q.magnitude (reference_iso hv L)) zero_le_two)).trans_eq (by ring)

/-- Any circuit separating each hidden pair by 1/4 in column norm
requires m ≤ 512 q². -/
theorem hybrid_lower (hv : IsIsometry V) (L : List (Access m H))
    (h : ∀ j, 1/4 ≤ ‖run V j false L - run V j true L‖) :
    (m:ℝ) ≤ 512*(L.length:ℝ)^2 := by
  have he (j : Fin m) : 1/4 ≤ ‖run V j false L - reference V L‖ +
      ‖run V j true L - reference V L‖ := by
    rw [norm_sub_rev (run V j true L)]
    exact (h j).trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
  have hu := (Finset.sum_le_sum (s := Finset.univ) fun j _ => he j)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hu
  have hh := hu.trans (add_le_add (hybrid hv false L) (hybrid hv true L))
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  by_cases hm : m = 0
  · subst m; rw [Nat.cast_zero]; positivity
  · apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
    nlinarith only [hs,congrArg (fun x => (L.length:ℝ)^2*x)
      (Real.sq_sqrt (show 0 ≤ 2*(m:ℝ) by positivity))]

end Qatlib.Papers.LindbladSim16.MainResults.SparseBound
