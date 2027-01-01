/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterScale
public import Qatlib.Papers.QImagTime19.MainResults.RegisterAlignment

@[expose] public section

/-!
# Testing the environment after an imaginary-time update

For any test on the outside register, its change times the post-filter
squared norm equals the connected correlation with the filter effect.
The test and the filter commute because their supports are disjoint.
This identity identifies the marginal needed between Equations (28)
and (31) of arXiv:1901.07653v3.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterIdentity

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.RegisterAlignment

universe u
variable {ι E D : Type u} [Fintype ι] [Fintype E] [Fintype D]

/-- Outside marginal in a fixed spatial splitting. -/
def marginal (e : ι ≃ E × D) (ψ : State ι) : Matrix E E ℂ :=
  reduced (amplitude e ψ)

/-- Operator on the outside wires leaving the chosen update region unchanged. -/
def exterior [DecidableEq D] (e : ι ≃ E × D) (A : Matrix E E ℂ) : Matrix ι ι ℂ :=
  lift (e.trans (Equiv.prodComm _ _)) A

/-- Moving a matrix across the inner product in the register convention. -/
theorem move (A : Matrix ι ι ℂ) (ψ φ : State ι) :
    inner ℂ (act A ψ) φ = inner ℂ ψ (act Aᴴ φ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change φ.ofLp ⬝ᵥ star (A *ᵥ ψ.ofLp) = (Aᴴ *ᵥ φ.ofLp) ⬝ᵥ star ψ.ofLp
  rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]

variable [DecidableEq D]

/-- A lifted outside test acts by left multiplication. -/
theorem outside_action (e : ι ≃ E × D) (A : Matrix E E ℂ) (ψ : State ι) :
    amplitude e (act (exterior e A) ψ) = A * amplitude e ψ := by
  ext a b
  change (exterior e A *ᵥ (EuclideanSpace.equiv ι ℂ) ψ) (e.symm (a,b)) = _
  rw [Matrix.mulVec, dotProduct, ← e.symm.sum_comp]
  simp [exterior, lift, Fintype.sum_prod_type, Matrix.mul_apply, amplitude, amp, ite_mul]

/-- The outside test has the same expectation on the joint state and
on the reduced state. No normalization is required. -/
theorem test (e : ι ≃ E × D) (A : Matrix E E ℂ) (ψ : State ι) :
    (A * marginal e ψ).trace = inner ℂ ψ (act (exterior e A) ψ) := by
  rw [inner_trace e, outside_action, marginal, reduced, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm]

variable [DecidableEq ι] [DecidableEq E]

omit [DecidableEq ι] in
/-- Matrices supported on opposite sides of the split commute. -/
theorem disjoint (e : ι ≃ E × D) (A : Matrix E E ℂ) (B : Matrix D D ℂ) :
    Commute (exterior e A) (lift e B) := by
  show exterior e A * lift e B = lift e B * exterior e A
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← e.symm.sum_comp, ← e.symm.sum_comp]
  simp [exterior, lift, Fintype.sum_prod_type, ite_mul, mul_ite, mul_comm]

/-- Exponentiating the local Hamiltonian preserves disjointness. -/
theorem commute_filter (e : ι ≃ E × D) (A : Matrix E E ℂ) (H : Matrix D D ℂ) (τ : ℝ) :
    Commute (exterior e A) (filterOp (lift e H) τ) := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact ((disjoint e A H).smul_right (-τ)).exp_right

omit [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D] in
/-- The expectation of the squared filter is real and equals the normalization weight. -/
theorem weight_eq (H : Matrix ι ι ℂ) (τ : ℝ) (ψ : State ι) :
    inner ℂ ψ (act (effect H τ) ψ) = weight H τ ψ := by
  rw [effect, act_mul, ← move, inner_self_eq_norm_sq_to_K, weight, Complex.ofReal_pow]
  rfl

omit [DecidableEq ι] [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D] in
/-- A normalized expectation is the corresponding quadratic form
divided by the squared norm of the input vector. -/
theorem rescale (A : Matrix ι ι ℂ) {x : State ι} (hx : x ≠ 0) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) * inner ℂ (normalize x) (act A (normalize x)) =
      inner ℂ x (act A x) := by
  have hn : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  rw [normalize, act_smul, inner_smul_left, inner_smul_right, map_inv₀,
    Complex.conj_ofReal, Complex.ofReal_pow]
  field_simp

omit [DecidableEq E] in
/-- The exact test identity for Equation (28), with its denominator
and the correct side of the cut specified explicitly. -/
theorem correlation (e : ι ≃ E × D) {H : Matrix ι ι ℂ} (τ : ℝ) (A : Matrix E E ℂ)
    {ψ : State ι} (hψ : ‖ψ‖ = 1) (hc : Commute (exterior e A) (filterOp H τ)) :
    (weight H τ ψ : ℂ) *
        (A * (marginal e (imaginaryStep H τ ψ) - marginal e ψ)).trace =
      connectedCorrelation ψ (effect H τ) (exterior e A) := by
  have hn : act (filterOp H τ) ψ ≠ 0 := by
    intro hx
    have h := weight_pos H τ hψ
    simp [weight, hx] at h
  rw [Matrix.mul_sub, Matrix.trace_sub, test, test, mul_sub,
    connectedCorrelation, weight_eq]
  change _ * inner ℂ (normalize (act (filterOp H τ) ψ))
    (act _ (normalize (act (filterOp H τ) ψ))) - _ = _
  rw [show (weight H τ ψ : ℂ) = ((‖act (filterOp H τ) ψ‖ ^ 2 : ℝ) : ℂ) from rfl,
    rescale _ hn, move, ← act_mul, ← act_mul, effect, Matrix.mul_assoc, hc.eq, Matrix.mul_assoc]

end Qatlib.Papers.QImagTime19.MainResults.FilterIdentity
