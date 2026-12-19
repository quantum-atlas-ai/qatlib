/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Polymorphic Frobenius-norm unitary invariance and product error bounds (`Q = 0`)

Uses Mathlib's canonical `Matrix.Norms.Frobenius` directly on arbitrary finite index types,
providing unitary left/right invariance and two-factor / multi-factor telescoping error bounds
without pulling in spectral-walk machinery.

## Main statements

* `frobenius_norm_sq_eq_trace_re`: `‖A‖ ^ 2 = (Aᴴ * A).trace.re` in Frobenius norm.
* `frobenius_norm_unitary_left`, `frobenius_norm_unitary_right`: unitary invariance of the
  Frobenius norm on rectangular matrices.
* `frobenius_product_error_le`, `frobenius_list_prod_sub_prod_le`: split-and-recombine and
  list-product telescoping error bounds in Frobenius norm.
* `trace_transpose_mul_orthogonal_left`, `trace_transpose_mul_orthogonal_right`,
  `trace_transpose_mul_orthogonal_left_right`: commutative-ring orthogonal trace invariance
  `Tr((L T Rᵀ)ᵀ (L T Rᵀ)) = Tr(Tᵀ T)`.
* `frobenius_norm_sq_eq_trace_real`, `frobenius_norm_orthogonal_left`,
  `frobenius_norm_orthogonal_right`, `frobenius_norm_orthogonal_left_right`: real Frobenius-norm
  orthogonal invariance.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.OperatorErrors.FrobeniusUnitary

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

/-- The squared Frobenius norm of a complex matrix equals the real part of `Tr(Aᴴ * A)`. -/
theorem frobenius_norm_sq_eq_trace_re {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) :
    ‖A‖ ^ 2 = (Matrix.trace (Aᴴ * A)).re := by
  have entry (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have nonneg : 0 ≤ ∑ i : I, ∑ j : J, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  simp_rw [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt nonneg, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Complex.re_sum, Matrix.conjTranspose_apply, entry]
  exact Finset.sum_comm

/-- Left multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem frobenius_norm_unitary_left {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (U : Matrix I I ℂ) (A : Matrix I J ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    ‖U * A‖ = ‖A‖ := by
  have hunit : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [frobenius_norm_sq_eq_trace_re, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U A, hunit, Matrix.one_mul]

/-- Right multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem frobenius_norm_unitary_right {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℂ) (U : Matrix J J ℂ) (hU : U ∈ Matrix.unitaryGroup J ℂ) :
    ‖A * U‖ = ‖A‖ := by
  have hunit : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [frobenius_norm_sq_eq_trace_re, Matrix.conjTranspose_mul]
  calc
    (Matrix.trace (Uᴴ * Aᴴ * (A * U))).re =
        (Matrix.trace (Uᴴ * (Aᴴ * A) * U)).re := by simp only [Matrix.mul_assoc]
    _ = (Matrix.trace (U * (Uᴴ * (Aᴴ * A)))).re := by rw [Matrix.trace_mul_comm]
    _ = (Matrix.trace (Aᴴ * A)).re := by rw [← Matrix.mul_assoc, hunit, Matrix.one_mul]

/-- Two-factor Frobenius product error bound requiring unitarity only on the two inner-transport
factors `u₂` and `v₁`. -/
theorem frobenius_product_error_le {I : Type*} [Fintype I] [DecidableEq I]
    (u₁ u₂ v₁ v₂ : Matrix I I ℂ)
    (hu₂ : u₂ ∈ Matrix.unitaryGroup I ℂ)
    (hv₁ : v₁ ∈ Matrix.unitaryGroup I ℂ) :
    ‖u₁ * u₂ - v₁ * v₂‖ ≤ ‖u₁ - v₁‖ + ‖u₂ - v₂‖ := by
  have split : u₁ * u₂ - v₁ * v₂ = (u₁ - v₁) * u₂ + v₁ * (u₂ - v₂) := by
    rw [sub_mul, mul_sub]
    abel
  calc
    ‖u₁ * u₂ - v₁ * v₂‖ ≤ ‖(u₁ - v₁) * u₂‖ + ‖v₁ * (u₂ - v₂)‖ := by
      rw [split]
      exact norm_add_le _ _
    _ = ‖u₁ - v₁‖ + ‖u₂ - v₂‖ := by
      rw [frobenius_norm_unitary_right _ _ hu₂, frobenius_norm_unitary_left _ _ hv₁]

private theorem list_prod_mem_unitaryGroup {I : Type*} [Fintype I] [DecidableEq I]
    (us : List (Matrix I I ℂ)) (hu : ∀ U ∈ us, U ∈ Matrix.unitaryGroup I ℂ) :
    us.prod ∈ Matrix.unitaryGroup I ℂ := by
  induction us with
  | nil => exact Submonoid.one_mem _
  | cons u us ih =>
    simp only [List.prod_cons]
    exact Submonoid.mul_mem _ (hu u (List.mem_cons_self ..))
      (ih fun v hv => hu v (List.mem_cons_of_mem u hv))

/-- Multi-factor unitary product error bound in Frobenius norm over a list of paired unitaries. -/
theorem frobenius_list_prod_sub_prod_le {I : Type*} [Fintype I] [DecidableEq I]
    (pairs : List (Matrix I I ℂ × Matrix I I ℂ))
    (hLeft : ∀ p ∈ pairs, p.1 ∈ Matrix.unitaryGroup I ℂ)
    (hRight : ∀ p ∈ pairs, p.2 ∈ Matrix.unitaryGroup I ℂ) :
    ‖(pairs.map Prod.fst).prod - (pairs.map Prod.snd).prod‖ ≤
      (pairs.map fun p => ‖p.1 - p.2‖).sum := by
  induction pairs with
  | nil =>
    simp
  | cons p ps ih =>
    have hL_tail : ∀ q ∈ ps, q.1 ∈ Matrix.unitaryGroup I ℂ :=
      fun q hq => hLeft q (List.mem_cons_of_mem p hq)
    have hR_tail : ∀ q ∈ ps, q.2 ∈ Matrix.unitaryGroup I ℂ :=
      fun q hq => hRight q (List.mem_cons_of_mem p hq)
    have hprod_unit : (ps.map Prod.fst).prod ∈ Matrix.unitaryGroup I ℂ := by
      apply list_prod_mem_unitaryGroup
      intro U hU
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hU
      exact hL_tail q hq
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine (frobenius_product_error_le p.1 (ps.map Prod.fst).prod p.2 (ps.map Prod.snd).prod
      hprod_unit (hRight p (List.mem_cons_self ..))).trans ?_
    exact add_le_add le_rfl (ih hL_tail hR_tail)

/-- Left multiplication by an orthogonal matrix (`Lᵀ * L = 1`) preserves `Tr(Tᵀ * T)` over any
commutative ring. -/
theorem trace_transpose_mul_orthogonal_left {X Y K : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] [CommRing K]
    (T : Matrix Y X K) (L : Matrix Y Y K) (hL : Lᵀ * L = 1) :
    ((L * T)ᵀ * (L * T)).trace = (Tᵀ * T).trace := by
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Lᵀ L, hL, Matrix.one_mul]

/-- Right multiplication by the transpose of an orthogonal matrix (`Rᵀ * R = 1`) preserves
`Tr(Tᵀ * T)` over any commutative ring. -/
theorem trace_transpose_mul_orthogonal_right {X Y K : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [CommRing K]
    (T : Matrix Y X K) (R : Matrix X X K) (hR : Rᵀ * R = 1) :
    ((T * Rᵀ)ᵀ * (T * Rᵀ)).trace = (Tᵀ * T).trace := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm R, Matrix.mul_assoc Tᵀ, Matrix.mul_assoc T, hR, Matrix.mul_one]

/-- Independent left and right orthogonal basis changes (`Lᵀ * L = 1`, `Rᵀ * R = 1`) preserve
`Tr(Tᵀ * T)` over any commutative ring (in particular over `ℝ`). -/
theorem trace_transpose_mul_orthogonal_left_right {X Y K : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [CommRing K]
    (T : Matrix Y X K) (L : Matrix Y Y K) (R : Matrix X X K)
    (hL : Lᵀ * L = 1) (hR : Rᵀ * R = 1) :
    ((L * T * Rᵀ)ᵀ * (L * T * Rᵀ)).trace = (Tᵀ * T).trace := by
  calc
    ((L * T * Rᵀ)ᵀ * (L * T * Rᵀ)).trace = ((L * T)ᵀ * (L * T)).trace :=
      trace_transpose_mul_orthogonal_right (L * T) R hR
    _ = (Tᵀ * T).trace :=
      trace_transpose_mul_orthogonal_left T L hL

/-- The squared Frobenius norm of a real matrix equals `Tr(Aᵀ * A)`. -/
theorem frobenius_norm_sq_eq_trace_real {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  have nonneg : 0 ≤ ∑ i : I, ∑ j : J, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  simp_rw [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt nonneg, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Real.norm_eq_abs, sq_abs, sq]
  exact Finset.sum_comm

/-- Left multiplication by a real orthogonal matrix (`Lᵀ * L = 1`) preserves the Frobenius norm. -/
theorem frobenius_norm_orthogonal_left {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (L : Matrix I I ℝ) (A : Matrix I J ℝ) (hL : Lᵀ * L = 1) :
    ‖L * A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_norm_sq_eq_trace_real, frobenius_norm_sq_eq_trace_real]
  exact trace_transpose_mul_orthogonal_left A L hL

/-- Right multiplication by the transpose of a real orthogonal matrix (`Rᵀ * R = 1`) preserves
the Frobenius norm. -/
theorem frobenius_norm_orthogonal_right {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (R : Matrix J J ℝ) (hR : Rᵀ * R = 1) :
    ‖A * Rᵀ‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_norm_sq_eq_trace_real, frobenius_norm_sq_eq_trace_real]
  exact trace_transpose_mul_orthogonal_right A R hR

/-- Independent left and right real orthogonal basis changes preserve the Frobenius norm. -/
theorem frobenius_norm_orthogonal_left_right {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) (L : Matrix I I ℝ) (R : Matrix J J ℝ)
    (hL : Lᵀ * L = 1) (hR : Rᵀ * R = 1) :
    ‖L * A * Rᵀ‖ = ‖A‖ := by
  rw [frobenius_norm_orthogonal_right _ R hR, frobenius_norm_orthogonal_left L A hL]

end Qatlib.Foundations.OperatorErrors.FrobeniusUnitary
