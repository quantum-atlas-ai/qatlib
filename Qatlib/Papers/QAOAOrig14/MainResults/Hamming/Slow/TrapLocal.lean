/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapRows
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Operator localization in the forbidden band
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


/-- Row functional of an operator in the symmetric sector. -/
def row (A : Op n) (i : Fin (n+1)) : Sector n →L[ℂ] ℂ :=
  (EuclideanSpace.proj i).comp A

/-- Exponentially small rows at depth d, with a common prefactor K. -/
def Localized (A : Op n) (K : ℝ) : Prop :=
  ∀ d (i : Fin (n+1)), Interior n i.val d → ‖row A i‖ ≤ K*decayRate^d

variable {A B : Op n} {K L : ℝ}

/-- A component of a normalized matrix input is controlled by the
corresponding operator row. -/
theorem row_estimate (A : Op n) (i : Fin (n+1)) (v : Sector n) :
    ‖A v i‖ ≤ ‖row A i‖*‖v‖ := (row A i).le_opNorm v

/-- Each row has norm at most the operator norm of the matrix. -/
theorem row_bound (A : Op n) (i : Fin (n+1)) : ‖row A i‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  exact fun x => (PiLp.norm_apply_le (A x) i).trans (A.le_opNorm _)

/-- Relaxing the prefactor preserves localization. -/
theorem Localized.mono (h : Localized A K) (hk : K ≤ L) : Localized A L := by
  intro d i hi
  exact (h d i hi).trans (mul_le_mul_of_nonneg_right hk (pow_nonneg decay_bounds.1.le _))

/-- The zero source is localized with arbitrary nonnegative prefactor. -/
theorem local_zero (h : 0 ≤ K) : Localized (0 : Op n) K := by
  intro d i _
  have he : row (0 : Op n) i = 0 := by ext; rfl
  rw [he,norm_zero]
  exact mul_nonneg h (pow_nonneg decay_bounds.1.le _)

/-- A difference of two localized operators retains the same
exponential factor, with additive prefactors. -/
theorem Localized.sub (ha : Localized A K) (hb : Localized B L) :
    Localized (A-B) (K+L) := by
  intro d i hi
  have he : row (A-B) i = row A i-row B i := by ext; rfl
  rw [he,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ha d i hi) (hb d i hi))

/-- Right multiplication preserves the decay rate. -/
theorem Localized.right (h : Localized A K) (B : Op n) : Localized (A*B) (K*‖B‖) := by
  intro d i hi
  change ‖(row A i).comp B‖ ≤ _
  apply ((row A i).opNorm_comp_le B).trans
  exact (mul_le_mul_of_nonneg_right (h d i hi) (norm_nonneg B)).trans_eq (by ring)

/-- Multiplication by a scalar preserves the decay rate. -/
theorem Localized.scale (h : Localized A K) (c : ℝ) : Localized (c • A) (|c| * K) := by
  intro d i hi
  have he : row (c • A) i = c • row A i := by ext; rfl
  rw [he,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h d i hi) (abs_nonneg _)

/-- Left multiplication by the terminal diagonal costs its largest
entry and preserves the exponential factor. -/
theorem Localized.cost (h : Localized A K) (hn : 4 ≤ n) :
    Localized (lift (rightCost n)*A) (6*(n:ℝ)^3*K) := by
  intro d i hi
  let c := cost13 3 n i.val+penalty n i.val
  have he : row (lift (rightCost n)*A) i = (c:ℂ) • row A i := by
    ext x
    exact diagonal_apply (fun j => cost13 3 n j.val+penalty n j.val) (A x) i
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (site_range hn i).1,
    mul_assoc]
  exact mul_le_mul (site_range hn i).2 (h d i hi) (norm_nonneg _) (by positivity)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
