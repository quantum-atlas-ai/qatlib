/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagReadout

@[expose] public section

/-!
# A common probe for all local erasure records

In the independent flag protocol of arXiv:2504.01065v1, pp. 5–6,
each fine record without an interaction factors over the three wires.
Its exact action on the four code columns fixes the relative response
to both flag values at address 00. A single superposition of these
two inputs detects every such record, with no choice of measurement
basis or assumption of uniform sampling.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagProbe

open Matrix
open Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction
open Qatlib.Papers.RiemannQITE25.MainResults.FlagReadout

/-- The product of two local maps and a local readout on the flag. -/
def Product (K : Readout) : Prop :=
  ∃ (A B : Matrix Bool Bool ℂ) (u : Bool → ℂ), ∀ y x t,
    K y (x,t) = A y.1 x.1 * B y.2 x.2 * u t

/-- On a nonzero product branch the relative flag response is fixed
by the phase array of the writer, independently of the record. -/
theorem ratio {K : Readout} {d : Pair → ℂ} {z : ℂ}
    (hk : Product K) (he : K * code d = z • 1) (hz : z ≠ 0) :
    K (false,false) ((false,false),true) * (d (false,false) * d (true,true)) =
      K (false,false) ((false,false),false) * (d (false,true) * d (true,false)) := by
  obtain ⟨A,B,u,h⟩ := hk
  let v (i j : Bool) := A i i * B j j * u (i && j) * d (i,j)
  have hv (i j : Bool) : v i j = z := by
    have he' := congrArg (fun M : Matrix Pair Pair ℂ => M (i,j) (i,j)) he
    simpa only [column,h,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using he'
  rw [h,h]
  apply mul_right_cancel₀ (mul_ne_zero hz hz)
  conv_lhs => rw [← show v false true * v true false = z * z by rw [hv,hv]]
  conv_rhs => rw [← show v false false * v true true = z * z by rw [hv,hv]]
  simp only [v,Bool.false_and,Bool.true_and]
  ring

/-- Unnormalized input of squared norm two. Half of its support lies
outside the AND code. It is used only to test trace preservation. -/
def probe (d : Pair → ℂ) : Pair × Bool → ℂ :=
  Pi.single ((false,false),false) (d (false,true) * d (true,false)) +
  Pi.single ((false,false),true) (d (false,false) * d (true,true))

/-- Every product branch accounts for at least four times its usual
weight on this probe before probe normalization. -/
theorem detects {K : Readout} {d : Pair → ℂ} {z : ℂ}
    (hk : Product K) (he : K * code d = z • 1) (hd : ∀ x, ‖d x‖ = 1) :
    4 * ‖z‖ ^ 2 ≤ ‖(K *ᵥ probe d) (false,false)‖ ^ 2 := by
  by_cases hz : z = 0
  · rw [hz,norm_zero]
    norm_num
  have h₀ := congrArg (fun M : Matrix Pair Pair ℂ => M (false,false) (false,false)) he
  have hw : ‖K (false,false) ((false,false),false)‖ = ‖z‖ := by
    simpa only [column, Bool.false_and, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one,norm_mul,hd] using congrArg norm h₀
  have hp : (K *ᵥ probe d) (false,false) =
      2 * (K (false,false) ((false,false),false) * (d (false,true) * d (true,false))) := by
    rw [probe,Matrix.mulVec_add,Pi.add_apply]
    simp only [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    rw [ratio hk he hz,two_mul]
  rw [hp]
  norm_num [norm_mul, hw, hd]
  nlinarith

variable {J : Type*} [Fintype J] {K : J → Readout} {d : Pair → ℂ}

private theorem sqsum {I : Type*} [Fintype I] (x : I → ℂ) :
    ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ x := by
  simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,dotProduct,
    Pi.star_apply,Complex.star_def]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Conservation of probability on arbitrary vectors in the three-wire
input space, with no condition relating the flag to the two controls. -/
theorem conservation (hc : ∑ j, (K j)ᴴ * K j = 1) (x : Pair × Bool → ℂ) :
    ∑ j, ∑ y, ‖(K j *ᵥ x) y‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [sqsum,Matrix.star_mulVec,← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← dotProduct_sum,← Matrix.sum_mulVec,hc,Matrix.one_mulVec]

/-- At most half the probability can be assigned to product records.
Zero-probability records may have arbitrary action outside the code. -/
theorem free_mass (hc : ∑ j, (K j)ᴴ * K j = 1) (he : Erases K d)
    (hd : ∀ x, ‖d x‖ = 1) (F : Finset J) (hf : ∀ j ∈ F, Product (K j)) :
    ∑ j ∈ F, ‖amplitude (K j) d‖ ^ 2 ≤ 1/2 := by
  have hq : ∑ i, ‖probe d i‖ ^ 2 = 2 := by
    simp [Fintype.sum_prod_type,probe,Pi.single_apply,hd]
    norm_num
  have hb : 4 * (∑ j ∈ F, ‖amplitude (K j) d‖ ^ 2) ≤ 2 := calc
    _ ≤ ∑ j ∈ F, ∑ y, ‖(K j *ᵥ probe d) y‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => (detects (hf j hj) (effective he j) hd).trans ?_
      exact Finset.single_le_sum (f := fun y => ‖(K j *ᵥ probe d) y‖ ^ 2)
        (fun y _ => sq_nonneg _) (Finset.mem_univ (false,false))
    _ ≤ ∑ j, ∑ y, ‖(K j *ᵥ probe d) y‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (f := fun j => ∑ y, ‖(K j *ᵥ probe d) y‖ ^ 2)
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = 2 := (conservation hc _).trans hq
  linarith

end Qatlib.Papers.RiemannQITE25.MainResults.FlagProbe
