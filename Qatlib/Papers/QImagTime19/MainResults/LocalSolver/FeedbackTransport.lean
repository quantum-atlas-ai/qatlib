/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FitTrajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transporting an ideal local approximation to a perturbed input

Let `A` be the unnormalized global filter, `V` a close unitary designed
at the ideal state `x`, and `c = ‖Ax‖`. On a perturbed input `y` use
the same `c` when estimating `(A − cV)y`. The small operator `A − cV`
then multiplies the input error. The eventual normalization on `y`
uses its own true norm. This distinction gives a feedback growth
factor approaching one as the step size tends to zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter

variable {ι : Type} [Fintype ι]

private theorem norm_scale (c : ℝ) (hc : 0 ≤ c) (u : State ι) :
    ‖(c:ℂ) • u‖ = c * ‖u‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]

private theorem scale_normalize {u : State ι} (hu : 1 ≤ 2 * ‖u‖) :
    (‖u‖:ℂ) • normalize u = u := by
  rw [normalize, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith : ‖u‖ ≠ 0)),
    one_smul]

private theorem normalize_competitor {u w : State ι} (hu : 1 ≤ 2 * ‖u‖) (hw : ‖w‖ = 1)
    {c : ℝ} (hc : 0 ≤ c) :
    ‖normalize u - w‖ ≤ 4 * ‖u - (c:ℂ) • w‖ := by
  have hd : ‖(c:ℂ) • w - (‖u‖:ℂ) • w‖ ≤ ‖u - (c:ℂ) • w‖ := by
    rw [← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, hw, mul_one]
    have h := abs_norm_sub_norm_le ((c:ℂ) • w) u
    rwa [norm_scale c hc, hw, mul_one, norm_sub_rev] at h
  have he : ‖u‖ * ‖normalize u - w‖ ≤ 2 * ‖u - (c:ℂ) • w‖ := by
    rw [← norm_scale ‖u‖ (norm_nonneg _), smul_sub, scale_normalize hu]
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((c:ℂ) • w) _).trans
      (by rw [two_mul]; exact add_le_add_right hd _)
  linarith only [he, mul_le_mul_of_nonneg_right hu (norm_nonneg (normalize u - w))]

private theorem residual_act (A V : Matrix ι ι ℂ) (c : ℝ) (z : State ι) :
    act (A - (c:ℂ) • V) z = act A z - (c:ℂ) • act V z := by
  simp only [act, Matrix.sub_mulVec, Matrix.smul_mulVec, map_sub, map_smul]

private theorem exp_half : Real.exp (1/2) ≤ 2 := by
  have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  norm_num at h
  exact h

variable [DecidableEq ι] [Nonempty ι] {H V : Matrix ι ι ℂ} {τ K : ℝ} {x y : State ι}

private theorem inverse_two (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) (hx : ‖x‖ = 1) :
    1 ≤ 2 * ‖act (filterOp H τ) x‖ :=
  (inverse_bound hH ht hx).trans (mul_le_mul_of_nonneg_right exp_half (norm_nonneg _))

private theorem shifted_filter (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) (hx : ‖x‖ = 1)
    (hv : V ∈ Matrix.unitaryGroup ι ℂ) (hk : 0 ≤ K)
    (hn : ‖V - 1‖ ≤ K * (Real.exp |τ| * |τ|)) :
    let A := filterOp H τ
    let c := ‖act A x‖
    ‖A - (c:ℂ) • V‖ ≤ (4 + 2*K) * |τ| := by
  intro A c
  have he := mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr ht).trans exp_half) (abs_nonneg τ)
  have hm : ‖A - 1‖ ≤ 2 * |τ| := by rw [norm_sub_rev]; exact (filter_distance hH τ).trans he
  have hd : |1-c| ≤ 2 * |τ| := by
    have h := abs_norm_sub_norm_le (act (1 : Matrix ι ι ℂ) x) (act A x)
    have h₁ := Matrix.l2_opNorm_mulVec (A-1) x
    rw [hx, mul_one] at h₁
    have hb : ‖act A x - act 1 x‖ ≤ ‖A-1‖ := by
      simpa only [act, Matrix.sub_mulVec, map_sub] using! h₁
    rw [act_one, hx, norm_sub_rev] at h
    rw [act_one] at hb
    exact h.trans (hb.trans hm)
  have hs : ‖V - (c:ℂ) • V‖ ≤ 2 * |τ| := by
    rw [show V - (c:ℂ) • V = ((1-c:ℝ):ℂ) • V from by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul],
      norm_smul, Complex.norm_real, Real.norm_eq_abs, CStarRing.norm_of_mem_unitary hv, mul_one]
    exact hd
  have hv' := hn.trans (mul_le_mul_of_nonneg_left he hk)
  rw [norm_sub_rev] at hv'
  linarith only [hm, hs, hv', norm_sub_le_norm_sub_add_norm_sub A 1 V,
    norm_sub_le_norm_sub_add_norm_sub A V ((c:ℂ) • V)]

/-- Transport a near-identity unitary designed for `x` to any unit
vector `y`. The factor `|τ|` multiplies the input-state perturbation. -/
theorem transport (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hv : V ∈ Matrix.unitaryGroup ι ℂ) (hk : 0 ≤ K)
    (hn : ‖V - 1‖ ≤ K * (Real.exp |τ| * |τ|)) :
    ‖imaginaryStep H τ y - act V y‖ ≤
      8 * ‖imaginaryStep H τ x - act V x‖ + (16 + 8*K) * |τ| * ‖x-y‖ := by
  let A := filterOp H τ
  let c := ‖act A x‖
  let R := A - (c:ℂ) • V
  have hc : c ≤ 2 := by
    have h := Matrix.l2_opNorm_mulVec A x
    rw [hx, mul_one] at h
    exact h.trans ((filter_norm hH ht).trans exp_half)
  have hi : ‖act R x‖ ≤ 2 * ‖imaginaryStep H τ x - act V x‖ := by
    have h : act R x = (c:ℂ) • (imaginaryStep H τ x - act V x) := by
      rw [smul_sub, show (c:ℂ) • imaginaryStep H τ x = act A x from
        scale_normalize (inverse_two hH ht hx)]
      exact residual_act A V c x
    rw [h, norm_scale c (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have hR : ‖R‖ ≤ (4 + 2*K) * |τ| := shifted_filter hH ht hx hv hk hn
  have hd : ‖act R y - act R x‖ ≤ (4 + 2*K) * |τ| * ‖x-y‖ := by
    rw [norm_sub_rev, ← act_sub]
    exact (Matrix.l2_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have h := normalize_competitor (inverse_two hH ht hy)
    ((norm_act_unitary hv y).trans hy) (norm_nonneg (act A x))
  rw [← residual_act] at h
  change ‖imaginaryStep H τ y - act V y‖ ≤ 4 * ‖act R y‖ at h
  linarith only [h, hi, hd, norm_le_norm_sub_add (act R y) (act R x)]

/-- Exponent for transport under clustering only along the ideal
trajectory. The argument is the domain Hilbert-space dimension. -/
def feedbackExponent (d : ℕ) : ℝ := 18 + 8 * Real.sqrt (2 * d)

theorem feedbackExponent_mono : Monotone feedbackExponent := by
  intro i j hij
  unfold feedbackExponent
  gcongr

private theorem combine {d : ℕ} (τ : ℝ) :
    Real.exp (2*|τ|) + (16 + 8 * Real.sqrt (2*d)) * |τ| ≤
      Real.exp (feedbackExponent d * |τ|) := by
  let b := (16 + 8 * Real.sqrt (2*d)) * |τ|
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have he : feedbackExponent d * |τ| = 2 * |τ| + b := by
    dsimp only [feedbackExponent, b]
    ring
  rw [he, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp b) (Real.exp_pos _).le)
  rw [mul_add, mul_one, add_comm _ (Real.exp _)]
  exact add_le_add_right (le_mul_of_one_le_left hb (Real.one_le_exp (by positivity))) _

variable {D E : Type} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype E] [DecidableEq E]

/-- Evaluate the new optimizer at the actual state `y`. The comparison
uses the close completion designed from `x` as a competitor at `y`.
The optimizer actually applied at `y` may be any original SVD choice. -/
theorem transport_optimum (e : ι ≃ E × D) {A : Matrix D D ℂ}
    (hH : ‖lift e A‖ ≤ 1) (ht : |τ| ≤ 1/2) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    let F := imaginaryStep (lift e A) τ
    let G := fun z => act (lift e (gate A τ (density e z)).val) z
    ‖F x - F y‖ + ‖F y - G y‖ ≤
      Real.exp (feedbackExponent (Fintype.card D) * |τ|) * ‖x-y‖ + 8 * ‖F x - G x‖ := by
  intro F G
  have hh := block_norm e (e (Classical.arbitrary ι)).1 (lift e A)
  rw [block_lift] at hh
  have hr : (density e x).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  obtain ⟨U, hu, hn⟩ := exists_near (hh.trans hH) τ hr
  have hV : LocalUnitary e (lift e U.val) := ⟨U.val, U.property, rfl⟩
  have hd : ‖lift e U.val - 1‖ ≤ Real.sqrt (2 * Fintype.card D) * (Real.exp |τ| * |τ|) := by
    have hl := lift_norm e (U.val - 1)
    have he : lift e (U.val-1) = lift e U.val - 1 := map_sub (insertion e) U.val 1 |>.trans
      (by rw [map_one]; rfl)
    rw [he] at hl
    exact hl.trans hn
  have h := transport hH ht hx hy (lift_unitary e U.property) (Real.sqrt_nonneg _) hd
  rw [act_eq_of_density e x hu] at h
  have h₁ : ‖F y - G y‖ ≤ 8 * ‖F x - G x‖ +
      (16 + 8 * Real.sqrt (2 * Fintype.card D)) * |τ| * ‖x-y‖ :=
    (optimal e A τ hy hV).trans h
  have h₂ : ‖F x - F y‖ ≤ Real.exp (2*|τ|) * ‖x-y‖ := filter_stability hH τ hx hy
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right
    (combine (d := Fintype.card D) τ) (norm_nonneg (x-y))]

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
