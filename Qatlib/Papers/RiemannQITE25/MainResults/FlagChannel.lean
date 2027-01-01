/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.ProjectiveFix.Instrument
public import Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction

@[expose] public section

/-!
# The resolved branches of exact flag erasure

For the measured AND protocol of arXiv:2504.01065v1, pp. 5–6, exact
recovery means that ignoring all branch records gives back the input
channel. Every resolved branch must then be scalar on the code. Its
probability and the independence of that probability from the input
are consequences, even with a reference register.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagChannel

open Matrix
open Qatlib.Foundations.MatrixAlgebra.ProjectiveFix
open Qatlib.Foundations.PureStateMath

variable {J I : Type*} [Fintype J] [Fintype I] [DecidableEq I]

private theorem zero_mass {z : J → ℂ} (h : ∑ j, z j * star (z j) = 0) (j : J) :
    z j = 0 := by
  have hm : ∑ j, ‖z j‖ ^ 2 = 0 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_zero, Complex.sq_norm, ← Complex.mul_conj,
      Complex.star_def] using h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => sq_nonneg ‖z a‖)).mp hm j (Finset.mem_univ _)
  simpa using hz

private theorem matrix_unit (A : J → Matrix I I ℂ) (x y u v : I) :
    ∑ j, A j y x * star (A j v u) = kraus A (Matrix.single x u 1) y v := by
  simp only [kraus,Matrix.sum_apply,Matrix.mul_apply,Matrix.single_apply,Matrix.conjTranspose_apply,
    mul_ite,ite_mul,mul_zero,zero_mul,mul_one,ite_and,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]

private theorem entries {A : J → Matrix I I ℂ} (h : ∀ ρ, kraus A ρ = ρ)
    (x y u v : I) :
    ∑ j, A j y x * star (A j v u) = (Matrix.single x u (1 : ℂ)) y v := by
  rw [matrix_unit,h]

/-- A diagonal operation is determined among Kraus channels by testing
the basis states and one matrix with no zero entry. A single pure
state with full support suffices for the latter test. -/
theorem diagonal_tests {A : J → Matrix I I ℂ} (b : I → ℂ) {X : Matrix I I ℂ}
    (hx : ∀ x y, X x y ≠ 0)
    (hb : ∀ x, kraus A (Matrix.single x x 1) = diagonal b * Matrix.single x x 1 * (diagonal b)ᴴ)
    (hs : kraus A X = diagonal b * X * (diagonal b)ᴴ) (ρ : Matrix I I ℂ) :
    kraus A ρ = diagonal b * ρ * (diagonal b)ᴴ := by
  have hg (f : I → ℂ) (M : Matrix I I ℂ) (x y : I) :
      (diagonal f * M * (diagonal f)ᴴ) x y = f x * star (f y) * M x y := by
    rw [Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.star_apply]
    ring
  have hd (j : J) : A j = diagonal (fun x => A j x x) := by
    ext x y
    rw [Matrix.diagonal_apply]
    split
    · next h => rw [h]
    · next h =>
      apply zero_mass (z := fun k => A k x y) _ j
      rw [matrix_unit,hb,hg]
      simp [Ne.symm h]
  have hm (M : Matrix I I ℂ) (x y : I) :
      kraus A M x y = (∑ j, A j x x * star (A j y y)) * M x y := by
    rw [kraus,Matrix.sum_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [hd j]
    exact hg _ _ _ _
  ext x y
  have hp := congrArg (fun M : Matrix I I ℂ => M x y) hs
  rw [hm,hg] at hp ⊢
  rw [mul_right_cancel₀ (hx x y) hp]

/-- Each Kraus operator in a representation of the identity channel is
a scalar times the identity. No purity or probability axiom is needed
for the individual outcomes. -/
theorem scalar {A : J → Matrix I I ℂ} (h : ∀ ρ, kraus A ρ = ρ) (i : I) (j : J) :
    A j = A j i i • (1 : Matrix I I ℂ) := by
  ext x y
  by_cases he : x = y
  · subst y
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    apply sub_eq_zero.mp
    refine zero_mass (z := fun k => A k x x - A k i i) ?_ j
    simp only [star_sub,sub_mul,mul_sub,Finset.sum_sub_distrib,entries h,Matrix.single_apply_same]
    ring
  · simp only [Matrix.smul_apply, Matrix.one_apply_ne he, smul_zero]
    exact zero_mass (z := fun k => A k x y)
      ((entries h y x y x).trans (by simp [Ne.symm he])) j

/-- The squared norms of the branch scalars sum to one. -/
theorem normalized {A : J → Matrix I I ℂ} (h : ∀ ρ, kraus A ρ = ρ) (i : I) :
    ∑ j, ‖A j i i‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_one, Complex.sq_norm, ← Complex.mul_conj,
    Complex.star_def, Matrix.single_apply_same] using entries h i i i i

/-- The recovered state, including a reference, has the same amplitudes
on every branch up to that branch's scalar. -/
theorem reference {A : J → Matrix I I ℂ} (h : ∀ ρ, kraus A ρ = ρ) (i : I) (j : J)
    {R : Type*} [Fintype R] [DecidableEq R] (ψ : QState (I × R)) :
    TensorGate (A j) (1 : Matrix R R ℂ) *ᵥ ψ = A j i i • ψ := by
  have he : TensorGate (A j) (1 : Matrix R R ℂ) = A j i i • 1 := by
    ext ⟨x,r⟩ ⟨y,s⟩
    rw [tensorGate_apply,congrArg (fun M : Matrix I I ℂ => M x y) (scalar h i j)]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [he,Matrix.smul_mulVec,Matrix.one_mulVec]

/-- Born probabilities of the resolved branches on arbitrary normalized
states of the code and a reference. -/
theorem born {A : J → Matrix I I ℂ} (h : ∀ ρ, kraus A ρ = ρ) (i : I) (j : J)
    {R : Type*} [Fintype R] [DecidableEq R] {ψ : QState (I × R)} (hψ : Normalized ψ) :
    ∑ x, ‖(TensorGate (A j) (1 : Matrix R R ℂ) *ᵥ ψ) x‖ ^ 2 = ‖A j i i‖ ^ 2 := by
  simp only [reference h i j,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum]
  rw [show ∑ x, ‖ψ x‖ ^ 2 = 1 from hψ, mul_one]

end Qatlib.Papers.RiemannQITE25.MainResults.FlagChannel
