/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two pointwise tests at a crossing

An explicit positive vector controls the ground energy from below.
A nodal eigenmode bounds the second eigenvalue from above. The
proofs use the true eigenvalue ordering including multiplicities.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Coherent Finset Matrix Real Tunneling
variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} {E : ℝ}

private theorem symmetric (ha : A.IsHermitian) (u v : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  have ht : Aᵀ = A := by ext i j; simpa using ha.apply i j
  rw [dotProduct_mulVec,← mulVec_transpose,ht]

variable [DecidableEq ι]

/-- A positive vector satisfying the componentwise lower test
gives a lower bound on the true ground energy. -/
theorem positive_test (ha : A.IsHermitian) (ho : OffNonpos A)
    {u : ι → ℝ} (hu : Ground A u) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (he : ∀ i, E*v i ≤ (A *ᵥ v) i) : E ≤ mean u A := by
  let z : ι → ℝ := fun i => |u i|
  have hz : A *ᵥ z = mean u A • z :=
    abs_eigen ha ho hu (ground_eigen ha hu (by rw [hu.1,mul_one]))
  obtain ⟨j,hj⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    have hh := hu.1
    simp [h] at hh
  have hp : 0 < z ⬝ᵥ v := by
    exact sum_pos' (fun i _ => mul_nonneg (abs_nonneg _) (hv i).le)
      ⟨j,mem_univ _,mul_pos (abs_pos.mpr hj) (hv j)⟩
  apply le_of_mul_le_mul_right _ hp
  have hh : E*(z ⬝ᵥ v) ≤ z ⬝ᵥ (A *ᵥ v) := by
    rw [dotProduct,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
  rw [symmetric ha,hz,smul_dotProduct,smul_eq_mul] at hh
  exact hh

/-- An eigenvector with a node beside a nonzero component along
a negative edge witnesses an excited level. Hence the second
ordered energy cannot exceed its eigenvalue. -/
theorem nodal_test (ha : A.IsHermitian) (ho : OffNonpos A)
    (hc : 2 ≤ Fintype.card ι) {v : ι → ℝ} (he : A *ᵥ v = E • v)
    {i j : ι} (hi : v i = 0) (hj : v j ≠ 0) (haij : A i j < 0)
    {u : ι → ℝ} (hu : Ground A u) : mean u A + lowTwoGapD A ha ≤ E := by
  obtain ⟨x,hx,hxe,hsep⟩ := separated ha hc
  have hne : E ≠ mean x A := by
    intro h
    rw [h] at he
    exact hj (propagate ha ho hx he hi haij)
  have horth : x ⬝ᵥ v = 0 := by
    have h := symmetric ha x v
    rw [he,hxe,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
    exact (mul_eq_zero.mp (by linarith only [h] : (E-mean x A)*(x ⬝ᵥ v)=0)).resolve_left
      (sub_ne_zero.mpr hne)
  let q := ∑ i, v i^2
  have hq : 0 < q := sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩
  let w := (√q)⁻¹ • v
  have hw : ∑ i, (w i)^2 = 1 := by
    simp only [w,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,inv_pow,sq_sqrt hq.le]
    exact inv_mul_cancel₀ hq.ne'
  have hw' : A *ᵥ w = E • w := by rw [show w = (√q)⁻¹ • v from rfl,mulVec_smul,he,smul_comm]
  have h := hsep w hw
  rw [show x ⬝ᵥ w = 0 by simp [w,dotProduct_smul,horth],mean_of_eigen hw' hw] at h
  linarith only [h,hu.2 _ hx.1]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
