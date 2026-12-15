/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Equations.CarlemanODE.DissipLift.TensorInsertions
public import Qatlib.Concepts.Dynamics.Equations.CarlemanODE.DissipLift.TridiagonalEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dissipativity of a finite rescaled Carleman coefficient

For the rescaled state `v = γ u`, lift the time-dependent quadratic coefficient
to the direct sum of degrees one through the truncation order. The diagonal
inserts the linear coefficient, the upper blocks insert the quadratic
coefficient divided by `γ`, and the lower blocks insert the constant
coefficient multiplied by `γ`. The degree-zero input contributes separately
to forcing in degree one.

The Loewner bound proves the matrix estimate used in [LiAn2026], Lemma 3.1
and Appendix A, with the coefficient budgets taken uniformly on a time set.
It also gives a sufficient condition stated directly in terms of the rescaled
budgets. The results concern the coefficient matrix and its forcing and initial
data. Trajectory existence, truncation error, and oracle costs are separate.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Qatlib.Concepts.CarlemanODE.DissipLift

/-- Time-dependent coefficients of a quadratic vector field on a finite coordinate space.
The constant coefficient is a column from the one-dimensional degree-zero power. -/
structure QuadraticField (ι : Type*) where
  /-- Constant (forcing) column. -/
  constant : ℝ → Matrix (TensorWord ι 1) (TensorWord ι 0) ℂ
  /-- Linear coefficient on degree one. -/
  linear : ℝ → Matrix (TensorWord ι 1) (TensorWord ι 1) ℂ
  /-- Quadratic map from degree two to degree one. -/
  quadratic : ℝ → Matrix (TensorWord ι 1) (TensorWord ι 2) ℂ

/-- The product basis of the retained tensor degrees `1, …, N`. -/
abbrev LiftIndex (ι : Type*) (N : ℕ) := BlockIndex (fun k => TensorWord ι (1 + k)) 0 N

variable {ι : Type*} [DecidableEq ι]

/-- The diagonal block in degree `1 + k` sums its linear insertions. -/
def linearBlock (F : QuadraticField ι) (t : ℝ) (k : ℕ) :
    Matrix (TensorWord ι (1 + k)) (TensorWord ι (1 + k)) ℂ :=
  tensorInsertions (F.linear t) k

/-- The upper block from degree `2 + k` to degree `1 + k`. -/
noncomputable def quadraticBlock (F : QuadraticField ι) (γ t : ℝ) (k : ℕ) :
    Matrix (TensorWord ι (1 + k)) (TensorWord ι (1 + (k + 1))) ℂ :=
  (γ : ℂ)⁻¹ • (tensorInsertions (F.quadratic t) k).submatrix (Equiv.refl _)
    (Equiv.cast (congrArg (TensorWord ι) (show 1 + (k + 1) = 2 + k by omega)))

/-- The lower block from degree `1 + k` to degree `2 + k`. -/
noncomputable def constantBlock (F : QuadraticField ι) (γ t : ℝ) (k : ℕ) :
    Matrix (TensorWord ι (1 + (k + 1))) (TensorWord ι (1 + k)) ℂ :=
  (γ : ℂ) • (tensorInsertions (F.constant t) (k + 1)).submatrix (Equiv.refl _)
    (Equiv.cast (congrArg (TensorWord ι) (show 1 + k = 0 + (k + 1) by omega)))

/-- The finite coefficient matrix of the Carleman lift of `v = γ u`. -/
noncomputable def liftMatrix (F : QuadraticField ι) (γ : ℝ) (N : ℕ) (t : ℝ) :
    Matrix (LiftIndex ι N) (LiftIndex ι N) ℂ :=
  blockTridiagonal (linearBlock F t) (quadraticBlock F γ t) (constantBlock F γ t) 0 N

/-- The inhomogeneous column of the truncated equation puts `γ F₀(t)` in degree one. -/
noncomputable def liftForcing (F : QuadraticField ι) (γ t : ℝ) (N : ℕ) :
    LiftIndex ι (N + 1) → ℂ :=
  Sum.elim (fun w => (γ : ℂ) * F.constant t w (Fin.elim0)) (fun _ => 0)

/-- Coordinates of successive tensor powers of the already rescaled initial vector. -/
noncomputable def tensorCoordinates (v : ι → ℂ) (k : ℕ) :
    (N : ℕ) → BlockIndex (fun j => TensorWord ι (1 + j)) k N → ℂ
  | 0 => PEmpty.elim
  | N + 1 => Sum.elim (fun w => ∏ i, v (w i)) (tensorCoordinates v (k + 1) N)

/-- Initial coordinates of the truncated lift of `u₀` under the scale `γ`. -/
noncomputable def liftInitial (γ : ℝ) (u₀ : ι → ℂ) (N : ℕ) : LiftIndex ι N → ℂ :=
  tensorCoordinates (fun i => (γ : ℂ) * u₀ i) 0 N

variable [Fintype ι]

/-- The quadratic block has at most `k + 1` copies of the rescaled quadratic norm. -/
theorem norm_quadratic_block_le (F : QuadraticField ι) {γ : ℝ} (hγ : 0 < γ)
    (t : ℝ) (k : ℕ) :
    ‖quadraticBlock F γ t k‖ ≤ (k + 1 : ℝ) * (‖F.quadratic t‖ / γ) := by
  unfold quadraticBlock
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  calc
    _ ≤ γ⁻¹ * ((k + 1 : ℝ) * ‖F.quadratic t‖) :=
      mul_le_mul_of_nonneg_left
        ((norm_submatrix_equiv_le _ _ _).trans (norm_tensor_insertions_le _ _))
        (inv_nonneg.mpr hγ.le)
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- The lower block has at most `k + 2` copies of the rescaled forcing norm. -/
theorem norm_constant_block_le (F : QuadraticField ι) {γ : ℝ} (hγ : 0 ≤ γ)
    (t : ℝ) (k : ℕ) :
    ‖constantBlock F γ t k‖ ≤ (k + 2 : ℝ) * (γ * ‖F.constant t‖) := by
  unfold constantBlock
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hγ]
  calc
    _ ≤ γ * ((↑(k + 1) + 1 : ℝ) * ‖F.constant t‖) :=
      mul_le_mul_of_nonneg_left
        ((norm_submatrix_equiv_le _ _ _).trans (norm_tensor_insertions_le _ _)) hγ
    _ = _ := by push_cast; ring

/-- A uniform linear dissipativity margin `b` and uniform forcing/quadratic bounds
`c,a` give the displayed Hermitian-sum bound at every time in `s` and every
positive truncation order. The balance condition compares the two rescaled
off-diagonal budgets. Equality in the total-budget condition is allowed. -/
theorem lift_add_adjoint_le (F : QuadraticField ι) (s : Set ℝ) {γ a b c : ℝ}
    (hγ : 0 < γ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hbalance : γ * c ≤ a / γ) (hbudget : a / γ + γ * c ≤ b)
    (hlinear : ∀ t ∈ s, F.linear t + (F.linear t)ᴴ ≤ ((-2 * b : ℝ) : ℂ) • 1)
    (hquadratic : ∀ t ∈ s, ‖F.quadratic t‖ ≤ a)
    (hconstant : ∀ t ∈ s, ‖F.constant t‖ ≤ c) :
    ∀ N t, t ∈ s → liftMatrix F γ (N + 1) t + (liftMatrix F γ (N + 1) t)ᴴ ≤
      ((2 * (a / γ + γ * c - b) : ℝ) : ℂ) • 1 := by
  intro N t ht
  let u := a / γ
  let l := γ * c
  have hu : 0 ≤ u := div_nonneg ha hγ.le
  have hl : 0 ≤ l := mul_nonneg hγ.le hc
  apply block_tridiagonal_add_adjoint_le _ _ _
    (fun k => -(k + 1 : ℝ) * b) (fun k => (k + 1 : ℝ) * u)
    (fun k => (k + 2 : ℝ) * l) (fun k => (k : ℝ) * u + (k + 1 : ℝ) * l)
  · intro k
    have heq : 2 * (-(k + 1 : ℝ) * b) = (k + 1 : ℝ) * (-2 * b) := by ring
    rw [heq]
    exact tensor_insertions_add_adjoint_le _ (hlinear t ht) k
  · intro k
    exact (norm_quadratic_block_le F hγ t k).trans <|
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hquadratic t ht) hγ.le) (by positivity)
  · intro k
    exact (norm_constant_block_le F hγ.le t k).trans <|
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hconstant t ht) hγ.le) (by positivity)
  · intro k
    push_cast
    ring
  · intro k
    have hr : u + l - b ≤ 0 := sub_nonpos.mpr hbudget
    have hprod := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) k) hr
    change l ≤ u at hbalance
    push_cast
    nlinarith only [hprod, hbalance]
  · exact add_nonneg (mul_nonneg (by positivity) hu) (mul_nonneg (by positivity) hl)

/-- The smaller-root rescaling identity gives the paper's uniform margin
`(1 - R) b` for the full Hermitian sum. These algebraic hypotheses also
allow a zero forcing budget. -/
theorem lift_add_adjoint_le_of_rescaling (F : QuadraticField ι) (s : Set ℝ)
    {γ a b c R : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hR : R ≤ 1) (hsmall : c * γ ^ 2 ≤ a)
    (hrescale : a / γ + γ * c = (1 + R) * b / 2)
    (hlinear : ∀ t ∈ s, F.linear t + (F.linear t)ᴴ ≤ ((-2 * b : ℝ) : ℂ) • 1)
    (hquadratic : ∀ t ∈ s, ‖F.quadratic t‖ ≤ a)
    (hconstant : ∀ t ∈ s, ‖F.constant t‖ ≤ c) :
    ∀ N t, t ∈ s → liftMatrix F γ (N + 1) t + (liftMatrix F γ (N + 1) t)ᴴ ≤
      ((-(1 - R) * b : ℝ) : ℂ) • 1 := by
  have hbalance : γ * c ≤ a / γ := by
    rw [le_div_iff₀ hγ]
    convert hsmall using 1
    ring
  have hbudget : a / γ + γ * c ≤ b := by
    rw [hrescale]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) hb]
  have heq : 2 * (a / γ + γ * c - b) = -(1 - R) * b := by rw [hrescale]; ring
  simpa only [heq] using
    lift_add_adjoint_le F s hγ ha hc hbalance hbudget hlinear hquadratic hconstant

end Qatlib.Concepts.CarlemanODE.DissipLift
