/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# A Gevrey estimate for the switching density

Section I.A of [ElgartHagedorn2012SwitchAdiab] integrates a normalized
bump. On the open unit interval we bound its complex extension on the
circle with radius three quarters of the distance to the nearer endpoint.
Cauchy's estimate gives the required order two with radius parameter one.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation

open Filter Set Metric

open scoped Topology ContDiff

/-- The unnormalized density exp(−1/(x(1−x))) inside (0,1) and zero elsewhere. -/
def bump (x : ℝ) : ℝ := expNegInvGlue (x * (1 - x))

/-- Smoothness at the endpoints follows from smooth gluing at zero. -/
theorem smooth_bump : ContDiff ℝ ∞ bump :=
  expNegInvGlue.contDiff.comp (contDiff_id.mul (contDiff_const.sub contDiff_id))

private def extension (z : ℂ) : ℂ := Complex.exp (-(z⁻¹ + (1 - z)⁻¹))

private theorem analytic {z : ℂ} (hz : z ≠ 0) (hz' : 1 - z ≠ 0) :
    AnalyticAt ℂ extension z := by
  unfold extension
  fun_prop

private theorem real_jet (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv n bump x = (iteratedDeriv n extension (x : ℂ)).re := by
  induction n generalizing x with
  | zero =>
    have hp := mul_pos hx.1 (sub_pos.mpr hx.2)
    have he : (x * (1 - x))⁻¹ = x⁻¹ + (1 - x)⁻¹ := by
      have h₁ := hx.1.ne'
      have h₂ := (sub_pos.mpr hx.2).ne'
      field_simp
      ring
    simp only [iteratedDeriv_zero, bump, expNegInvGlue, ite_eq_right hp.not_ge, he, extension,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_add,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
  | succ n ih =>
    have he : iteratedDeriv n bump =ᶠ[𝓝 x] fun t => (iteratedDeriv n extension (t : ℂ)).re := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact ih t ht
    have ha : AnalyticAt ℂ (iteratedDeriv n extension) (x : ℂ) := by
      clear ih he
      induction n with
      | zero =>
        rw [iteratedDeriv_zero]
        apply analytic
        · exact_mod_cast hx.1.ne'
        · exact_mod_cast (sub_pos.mpr hx.2).ne'
      | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
    rw [iteratedDeriv_succ, he.deriv_eq, iteratedDeriv_succ]
    exact ha.differentiableAt.hasDerivAt.real_of_complex.deriv

private theorem reciprocal {z : ℂ} {x : ℝ} (hx : 0 < x) (hz : ‖z - (x : ℂ)‖ < x) :
    z ≠ 0 ∧ 1 / (2 * x) ≤ z⁻¹.re := by
  have hn : z ≠ 0 := by
    rintro rfl
    simp [Real.norm_eq_abs, abs_of_pos hx] at hz
  refine ⟨hn, ?_⟩
  rw [Complex.inv_re, div_le_div_iff₀ (by positivity) (Complex.normSq_pos.mpr hn)]
  have hc : Complex.normSq (z - (x : ℂ)) < x ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    gcongr
  rw [Complex.normSq_sub] at hc
  simp only [Complex.normSq_ofReal, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hc
  nlinarith

private theorem disk {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : ‖z - (x : ℂ)‖ ≤ 3 / 4 * min x (1 - x)) :
    (z ≠ 0 ∧ 1 - z ≠ 0) ∧ ‖extension z‖ ≤ Real.exp (-(1 / (2 * min x (1 - x)))) := by
  have hy := sub_pos.mpr hx.2
  have hd := lt_min hx.1 hy
  have ht : ‖z - (x : ℂ)‖ < min x (1 - x) := hz.trans_lt (by linarith)
  obtain ⟨hn, h₁⟩ := reciprocal hx.1 (lt_min_iff.mp ht).1
  have he : 1 - z - ((1 - x : ℝ) : ℂ) = -(z - (x : ℂ)) := by push_cast; ring
  have hw : ‖1 - z - ((1 - x : ℝ) : ℂ)‖ < 1 - x := by
    rw [he, norm_neg]
    exact (lt_min_iff.mp ht).2
  obtain ⟨hm, h₂⟩ := reciprocal hy hw
  refine ⟨⟨hn, hm⟩, ?_⟩
  rw [extension, Complex.norm_exp, Complex.neg_re, Complex.add_re, Real.exp_le_exp, neg_le_neg_iff]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rcases le_total x (1 - x) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right h]
  exact le_add_of_nonneg_left (by have := hx.1; positivity)

private theorem rate {u : ℝ} (hu : 0 < u) :
    8 / 3 * u ≤ Real.exp u := by
  have hu' : u ≤ Real.exp (u - 1) := by simpa using Real.add_one_le_exp (u - 1)
  calc
    _ ≤ Real.exp 1 * Real.exp (u - 1) :=
      mul_le_mul (by linarith [Real.exp_one_gt_d9]) hu' hu.le (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_sub_cancel]

private theorem cauchy_to_gevrey (n : ℕ) (d : ℝ) (hd : 0 < d) :
    (n.factorial : ℝ) * Real.exp (-(1 / (2 * d))) / (3 / 4 * d) ^ n ≤ (n : ℝ) ^ (2 * n) := by
  by_cases hn : n = 0
  · subst n
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, div_one, mul_zero]
    exact Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))
  have hp : 0 < (n : ℝ) := by positivity
  let u := 1 / (2 * d) / (n : ℝ)
  have he : (3 / 4 * d)⁻¹ ≤ (n : ℝ) * Real.exp u := by
    have h := mul_le_mul_of_nonneg_left (rate (show 0 < u by unfold u; positivity)) hp.le
    refine le_trans (le_of_eq ?_) h
    unfold u
    field_simp
    ring
  have h₁ : ((3 / 4 * d)⁻¹) ^ n ≤ (n : ℝ) ^ n * Real.exp (1 / (2 * d)) := by
    have hx := pow_le_pow_left₀ (by positivity) he n
    rw [mul_pow, ← Real.exp_nat_mul, show n * u = 1 / (2 * d) by unfold u; field_simp] at hx
    exact hx
  have hf : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  rw [div_eq_mul_inv, ← inv_pow, Real.exp_neg, mul_right_comm,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), two_mul, pow_add, mul_assoc]
  exact mul_le_mul hf h₁ (by positivity) (by positivity)

private theorem interior_bound (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖iteratedDeriv n bump x‖ ≤ (n : ℝ) ^ (2 * n) := by
  let d := min x (1 - x)
  have hd : 0 < d := lt_min hx.1 (sub_pos.mpr hx.2)
  have ha : DifferentiableOn ℂ extension (closedBall (x : ℂ) (3 / 4 * d)) := by
    intro z hz
    obtain ⟨hn, hm⟩ := (disk hx (mem_closedBall_iff_norm.mp hz)).1
    exact (analytic hn hm).differentiableAt.differentiableWithinAt
  rw [real_jet n x hx, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans (le_trans ?_ (cauchy_to_gevrey n d hd))
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity)
    (ha.mono closure_ball_subset_closedBall).diffContOnCl
    (fun z hz => (disk hx (mem_sphere_iff_norm.mp hz).le).2)

/-- The k-th derivative of the unnormalized density on [0,1] has absolute
value at most k^(2k), including k = 0 and the endpoints. -/
theorem bump_bound (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDeriv n bump x‖ ≤ (n : ℝ) ^ (2 * n) := by
  have hc := isClosed_le ((smooth_bump.continuous_iteratedDeriv n (by simp)).norm)
    (continuous_const (y := (n : ℝ) ^ (2 * n)))
  exact closure_minimal (fun y hy => interior_bound n y hy) hc
    (show x ∈ closure (Ioo (0 : ℝ) 1) by rw [closure_Ioo zero_ne_one]; exact hx)

end Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation
