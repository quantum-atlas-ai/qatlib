/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchAngle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A polynomial correction for the search endpoint

The rotating equations for the schedule in Eq. (17) of [RolandCerf2002]
permit a more precise endpoint estimate. Put `h = ω √N`, where `ω` is
the angular speed, and `u = x²` for the angular cosine `x`. A vector
with polynomial coefficients in `h²` and `u` follows the same rotation
up to a sixth-order residual. The derivative of its scalar product
with the true state therefore contains only that residual. A further
correction makes the residual proportional to the actual excitation.
All coefficient identities below are exact.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search.Endpoint

/-- Axial weight of the polynomial approximation, with `r = h²`. -/
def axialWeight (r u : ℝ) : ℝ :=
  1 + (-r/2 + r^2/2 - r^3/2)*u + (-9*r^2/8 + 45*r^3/4)*u^2 - 225*r^3/16*u^3

/-- Coefficient of the in-plane component `-h² x z`, where `z` is
the angular sine. -/
def sideWeight (r u : ℝ) : ℝ :=
  (1-r+r^2) + (9*r/2 - 45*r^2)*u + 675*r^2/8*u^2

/-- Coefficient of the transverse component `h x`. -/
def phaseWeight (r u : ℝ) : ℝ :=
  (1-r+r^2) + (3*r/2 - 15*r^2)*u + 135*r^2/8*u^2

private def defect (u : ℝ) := -1 + 273/2*u - 4725/8*u^2 + 7875/16*u^3

private def defectSlope (u : ℝ) := 273/2 - 4725/4*u + 23625/16*u^2

private def sideSlope (r u : ℝ) := (9*r/2 - 45*r^2) + 675*r^2/4*u

private def phaseSlope (r u : ℝ) := (3*r/2 - 15*r^2) + 135*r^2/4*u

variable {t d : ℝ} {u : ℝ → ℝ}

private theorem axial_derivative (r : ℝ) (hd : HasDerivAt u d t) :
    HasDerivAt (fun p => axialWeight r (u p)) (-(r/2)*sideWeight r (u t)*d) t := by
  have h₁ := (hd.const_mul (-r/2 + r^2/2 - r^3/2)).const_add 1
  have h₂ := (hd.fun_pow 2).const_mul (-9*r^2/8 + 45*r^3/4)
  have h₃ := (hd.fun_pow 3).const_mul (225*r^3/16)
  convert! (h₁.add h₂).sub h₃ using 1
  norm_num [sideWeight]
  ring

private theorem side_derivative (r : ℝ) (hd : HasDerivAt u d t) :
    HasDerivAt (fun p => sideWeight r (u p)) (sideSlope r (u t)*d) t := by
  have h₁ := (hd.const_mul (9*r/2 - 45*r^2)).const_add (1-r+r^2)
  have h₂ := (hd.fun_pow 2).const_mul (675*r^2/8)
  convert! h₁.add h₂ using 1
  norm_num [sideSlope]
  ring

private theorem phase_derivative (r : ℝ) (hd : HasDerivAt u d t) :
    HasDerivAt (fun p => phaseWeight r (u p)) (phaseSlope r (u t)*d) t := by
  have h₁ := (hd.const_mul (3*r/2 - 15*r^2)).const_add (1-r+r^2)
  have h₂ := (hd.fun_pow 2).const_mul (135*r^2/8)
  convert! h₁.add h₂ using 1
  norm_num [phaseSlope]
  ring

private theorem defect_derivative (hd : HasDerivAt u d t) :
    HasDerivAt (fun p => defect (u p)) (defectSlope (u t)*d) t := by
  have h₁ := (hd.const_mul (273/2)).const_add (-1)
  have h₂ := (hd.fun_pow 2).const_mul (4725/8)
  have h₃ := (hd.fun_pow 3).const_mul (7875/16)
  convert! (h₁.sub h₂).add h₃ using 1
  norm_num [defectSlope]
  ring

private def side (h x z : ℝ) := -(h^2)*x*z*sideWeight (h^2) (x^2)
private def phase (h x : ℝ) := h*x*phaseWeight (h^2) (x^2)

private theorem identities (r u : ℝ) :
    phaseWeight r u + 2*u*phaseSlope r u = sideWeight r u ∧
    r*((1-2*u)*sideWeight r u + 2*u*(1-u)*sideSlope r u) =
      axialWeight r u - phaseWeight r u - r^3 * defect u := by
  constructor <;>
    simp only [phaseWeight, phaseSlope, sideWeight, sideSlope, axialWeight, defect] <;> ring

variable {h ω g : ℝ} {x z A B Y : ℝ → ℝ}

private theorem approx_motion (hx : HasDerivAt x (-ω * z t) t)
    (hz : HasDerivAt z (ω * x t) t) (hcircle : x t ^ 2 + z t ^ 2 = 1)
    (hω : g * (h*x t) = ω) :
    HasDerivAt (fun p => axialWeight (h^2) (x p^2)) (-ω * side h (x t) (z t)) t ∧
    HasDerivAt (fun p => side h (x p) (z p))
      (ω * axialWeight (h^2) (x t^2) - g * phase h (x t) -
        ω * (h^2)^3 * defect (x t^2)) t ∧
    HasDerivAt (fun p => phase h (x p)) (g * side h (x t) (z t)) t := by
  have hu : HasDerivAt (fun p => x p ^ 2) (-2*ω*x t*z t) t := by
    convert! hx.fun_pow 2 using 1
    norm_num
    ring
  obtain ⟨h₁, h₂⟩ := identities (h^2) (x t^2)
  refine ⟨?_, ?_, ?_⟩
  · convert! axial_derivative (h^2) hu using 1
    unfold side
    ring
  · convert! (((hx.const_mul (-(h^2))).mul hz).mul (side_derivative (h^2) hu)) using 1
    unfold phase
    rw [← mul_assoc g, hω]
    simp only [Pi.mul_apply]
    linear_combination -ω*h₂ -
      (ω*h^2*(sideWeight (h^2) (x t^2) + 2*x t^2*sideSlope (h^2) (x t^2)))*hcircle
  · convert! (hx.const_mul h).mul (phase_derivative (h^2) hu) using 1
    unfold side
    linear_combination (ω*h*z t)*h₁ - (h*z t*sideWeight (h^2) (x t^2))*hω

private def score (h x z A B Y : ℝ) :=
  axialWeight (h^2) (x^2)*A + side h x z*B + phase h x*Y - (h^2)^3*defect (x^2)*(A-1)

private theorem score_derivative (hx : HasDerivAt x (-ω * z t) t)
    (hz : HasDerivAt z (ω * x t) t) (hcircle : x t ^ 2 + z t ^ 2 = 1)
    (hω : g * (h*x t) = ω)
    (hA : HasDerivAt A (-ω * B t) t)
    (hB : HasDerivAt B (ω * A t - g * Y t) t)
    (hY : HasDerivAt Y (g * B t) t) :
    HasDerivAt (fun p => score h (x p) (z p) (A p) (B p) (Y p))
      ((h^2)^3 * defectSlope (x t^2) * ω * (2*x t*z t) * (A t-1)) t := by
  obtain ⟨ha, hb, hc⟩ := approx_motion hx hz hcircle hω
  have hu : HasDerivAt (fun p => x p^2) (-2*ω*x t*z t) t := by
    convert! hx.fun_pow 2 using 1
    norm_num
    ring
  have hd := ((defect_derivative hu).const_mul ((h^2)^3)).mul (hA.sub_const 1)
  convert! (((ha.mul hA).add (hb.mul hB)).add (hc.mul hY)).sub hd using 1
  ring

private theorem defect_bounds {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) :
    |defect a| ≤ 1221 ∧ |defectSlope a| ≤ 2800 := by
  have h₂ : a^2 ≤ 1 := pow_le_one₀ h₀ h₁
  have h₃ : a^3 ≤ 1 := pow_le_one₀ h₀ h₁
  have h₄ := pow_nonneg h₀ 3
  unfold defect defectSlope
  constructor <;> rw [abs_le] <;> constructor <;> linarith [sq_nonneg a]

private theorem score_rate_bound {x z A h ω : ℝ} (hω : 0 ≤ ω)
    (hc : x^2 + z^2 = 1) (hA : |A-1| ≤ 2*h^2) :
    |(h^2)^3 * defectSlope (x^2) * ω * (2*x*z) * (A-1)| ≤
      5600 * ω * (h^2)^4 := by
  have hs := (defect_bounds (sq_nonneg x) (by linarith [sq_nonneg z])).2
  have hx : |2*x*z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (x-z), sq_nonneg (x+z)]
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (h^2)^3),
    abs_of_nonneg hω]
  calc
    _ ≤ (h^2)^3 * 2800 * ω * 1 * (2*h^2) := by gcongr
    _ = _ := by ring

open Set

private theorem score_change {T : ℝ} {g : ℝ → ℝ} (hT : 0 < T) (hω : 0 ≤ ω)
    (hturn : ω*T ≤ 4) (hx : ContinuousOn x (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T))
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hY : ContinuousOn Y (Icc 0 T))
    (hc : ∀ t ∈ Icc 0 T, x t ^ 2 + z t ^ 2 = 1)
    (ha : ∀ t ∈ Icc 0 T, |A t-1| ≤ 2*h^2)
    (hd : ∀ t ∈ Ioo 0 T, g t * (h*x t) = ω ∧
      HasDerivAt x (-ω * z t) t ∧ HasDerivAt z (ω * x t) t ∧
      HasDerivAt A (-ω * B t) t ∧ HasDerivAt B (ω * A t - g t * Y t) t ∧
      HasDerivAt Y (g t * B t) t) :
    |score h (x T) (z T) (A T) (B T) (Y T) - score h (x 0) (z 0) (A 0) (B 0) (Y 0)| ≤
      22400 * (h^2)^4 := by
  let f (u : ℝ) := score h (x u) (z u) (A u) (B u) (Y u)
  let D (u : ℝ) := (h^2)^3 * defectSlope (x u^2) * ω * (2*x u*z u) * (A u-1)
  have hcont : ContinuousOn f (Icc 0 T) := by
    unfold f score side phase defect axialWeight sideWeight phaseWeight
    fun_prop
  have hf (u : ℝ) (hu : u ∈ Ioo 0 T) : HasDerivAt f (D u) u := by
    obtain ⟨he, hx', hz', hA', hB', hY'⟩ := hd u hu
    exact score_derivative hx' hz' (hc u (Ioo_subset_Icc_self hu)) he hA' hB' hY'
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f D hT hcont hf
  have hmem := Ioo_subset_Icc_self hu
  have hb : |D u| ≤ 5600 * ω * (h^2)^4 := score_rate_bound hω (hc u hmem) (ha u hmem)
  rw [sub_zero, eq_div_iff hT.ne'] at he
  change |f T - f 0| ≤ _
  rw [← he, abs_mul, abs_of_pos hT]
  exact (mul_le_mul_of_nonneg_right hb hT.le).trans (by
    nlinarith only [mul_le_mul_of_nonneg_right hturn (by positivity : 0 ≤ (h^2)^4)])

/-- Squared length of the two correction components perpendicular to
the ground axis. Their signs at the endpoints need not be tracked. -/
def transverseWeightSq (r u : ℝ) :=
  r*u*((phaseWeight r u)^2 + r*(1-u)*(sideWeight r u)^2)

private theorem transverse_eq {x z : ℝ} (hc : x^2+z^2 = 1) (h : ℝ) :
    side h x z ^ 2 + phase h x ^ 2 = transverseWeightSq (h^2) (x^2) := by
  unfold side phase transverseWeightSq
  linear_combination (h^4*x^2*(sideWeight (h^2) (x^2))^2)*hc

private theorem projected {a b c D A B Y : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ D)
    (hn : A^2+B^2+Y^2 = 1) (he : a*(1-A) ≤ b*B+c*Y+D) :
    (a^2 + (b^2+c^2)) * ((1-A)/2) ≤ (b^2+c^2) + a*D := by
  have h : 0 ≤ 1-A := by nlinarith [sq_nonneg B, sq_nonneg Y]
  rcases h.eq_or_lt with hz | hp
  · rw [← hz, zero_div, mul_zero]
    positivity
  have h₁ := mul_le_mul_of_nonneg_left he (mul_nonneg ha hp.le)
  have h₂ : (b*B+c*Y)^2 ≤ (b^2+c^2)*(B^2+Y^2) := by
    nlinarith only [sq_nonneg (b*Y-c*B)]
  rw [show B^2+Y^2 = 1-A^2 by linarith only [hn]] at h₂
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h₁, h₂, sq_nonneg (a*(1-A) - (b*B+c*Y))]

private theorem terminal_inequality {A B Y x z : ℝ}
    (hc : x^2+z^2=1) (hn : A^2+B^2+Y^2=1)
    (ha : 0 ≤ axialWeight (h^2) (x^2)) (he : |A-1| ≤ 2*h^2)
    (hs : |score h x z A B Y - axialWeight (h^2) (x^2)| ≤ 22400*(h^2)^4) :
    ((axialWeight (h^2) (x^2))^2 + transverseWeightSq (h^2) (x^2)) * ((1-A)/2) ≤
      transverseWeightSq (h^2) (x^2) + axialWeight (h^2) (x^2)*(25000*(h^2)^4) := by
  rw [← transverse_eq hc]
  apply projected ha (by positivity) hn
  have hd := (defect_bounds (sq_nonneg x) (by linarith [sq_nonneg z])).1
  have hbd : |(h^2)^3*defect (x^2)*(A-1)| ≤ 2442*(h^2)^4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (h^2)^3)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity)) he
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  unfold score at hs
  linarith only [(abs_le.mp hs).1, (abs_le.mp hbd).1, pow_nonneg (sq_nonneg h) 4]

open Qatlib.Foundations.PureStateMath
open GapSchedule
open scoped Matrix.Norms.L2Operator

/-- An explicit endpoint bound for the original schedule. The weights
and the remainder depend only on the problem size and the prescribed
speed, independently of the marked item. -/
theorem endpoint_estimate {N : ℕ} (hN : 1 < N) (m : Fin N) {ε : ℝ} (hε : 0 < ε) :
    let u := 1/(N:ℝ)
    let r := rotationScale ε N ^ 2
    let a := axialWeight r u
    let b := transverseWeightSq r u
    let T := localAdiabaticTime ε N
    0 ≤ a → (a^2+b) * (1 - BornProb (run m (clock ε N) T) m) ≤ b + a*(25000*r^4) := by
  intro u r a b T ha
  let σ := clock ε N
  let v := reducedRun N σ
  let x := fun t => angleCos N (σ t)
  let z := fun t => angleSin N (σ t)
  let A := fun t => axial N (σ t) (v t)
  let B := fun t => lateral N (σ t) (v t)
  let Y := fun t => transverse (v t)
  let h := rotationScale ε N
  let ω := angularSpeed ε N
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have hT : 0 < T := local_elapsed_time_pos hε hn
  have hω : 0 ≤ ω := by unfold ω angularSpeed turnFactor; positivity
  have hσ : Continuous σ := clock_continuous hε hn
  have h₀ : σ 0 = 0 := (clock_on (left_mem_Icc.mpr hT.le)).trans
    (elapsed_schedule_endpoints hε hn).1
  have h₁ : σ T = 1 := (clock_on (right_mem_Icc.mpr hT.le)).trans
    (elapsed_schedule_endpoints hε hn).2
  have hg (t) : 0 < gap N (σ t) := Real.sqrt_pos.mpr (gapSq_pos hn)
  have hc : Continuous (fun t => gap N (σ t)) := by unfold gap gapSq; fun_prop
  obtain ⟨hsol, hi⟩ := reduced_solves N hσ T
  have hv : ContinuousOn v (Icc 0 T) := hsol.continuous
  have hxc : Continuous x := continuous_const.div (continuous_const.mul hc)
    (fun t => (mul_pos (Real.sqrt_pos.mpr hp) (hg t)).ne')
  have hzc : Continuous z := by
    change Continuous (fun t => Real.sqrt ((N:ℝ)-1)*(2*σ t-1)*x t)
    fun_prop
  have hAc : ContinuousOn A (Icc 0 T) := by
    have hq : ContinuousOn (fun t => leakage N (σ t) (v t)) (Icc 0 T) := by
      unfold leakage
      apply ContinuousOn.div_const
      apply ContinuousOn.sub continuousOn_const
      refine ContinuousOn.div ?_ hc.continuousOn (fun t _ => (hg t).ne')
      unfold fieldZ fieldX coherence imbalance
      fun_prop
    exact continuousOn_const.sub (hq.const_mul 2)
  have hBc : ContinuousOn B (Icc 0 T) := by
    refine ContinuousOn.div ?_ hc.continuousOn (fun t _ => (hg t).ne')
    unfold fieldZ fieldX coherence imbalance
    fun_prop
  have hYc : ContinuousOn Y (Icc 0 T) := by unfold Y transverse; fun_prop
  have hcirc (t) (_ : t ∈ Icc 0 T) : x t ^ 2 + z t ^ 2 = 1 := angle_circle hn _
  have hunit (t) (ht : t ∈ Icc 0 T) : A t ^ 2 + B t ^ 2 + Y t ^ 2 = 1 :=
    moving_sphere hn _ (reduced_normalized hN hσ ht.1)
  have hax (t) (ht : t ∈ Icc 0 T) : |A t-1| ≤ 2*h^2 := by
    have hl := local_leakage hN hε ht
    have hl₀ := (leakage_range hn (reduced_normalized hN hσ ht.1) (σ t)).1
    have he : loss N ε = h^2/(1+h^2) := by
      rw [loss, show h = rotationScale ε N from rfl, scale_sq hn,
        show ((N:ℝ)-1)/N = 1-1/(N:ℝ) by field_simp]
    rw [he] at hl
    have hu := hl.trans (div_le_self (sq_nonneg h) (le_add_of_nonneg_right (sq_nonneg _)))
    change |1 - 2 * leakage N (σ t) (v t) - 1| ≤ _
    change leakage N (σ t) (v t) ≤ _ at hu
    rw [abs_le]
    constructor <;> linarith [sq_nonneg h]
  have hs : |score h (x T) (z T) (A T) (B T) (Y T) - score h (x 0) (z 0) (A 0) (B 0) (Y 0)| ≤
      22400 * (h^2)^4 := by
    refine score_change (g := fun t => gap N (σ t)) hT hω (total_turn hε hn)
      hxc.continuousOn hzc.continuousOn hAc hBc hYc hcirc hax ?_
    intro t ht
    have hd := clock_rate hε hn ht
    obtain ⟨hx, hz⟩ := angle_motion hn hd
    refine ⟨?_, hx, hz, moving_motion hn hd hsol ht⟩
    unfold x h rotationScale angleCos ω
    field_simp [(hg t).ne']
  have hA₀ : A 0 = 1 := by
    rw [show A 0 = axial N (σ 0) (v 0) from rfl, h₀, show v 0 = start N from hi,
      axial, leakage_start hN]
    ring
  have hY₀ : Y 0 = 0 := by rw [show Y 0 = transverse (v 0) from rfl,
    show v 0 = start N from hi, transverse_start]
  have hB₀ : B 0 = 0 := by
    have hm := hunit 0 (left_mem_Icc.mpr hT.le)
    rw [hA₀, hY₀] at hm
    exact sq_eq_zero_iff.mp (by linarith only [hm])
  have hstart : x 0 ^ 2 = u := by unfold x; rw [h₀]; exact (angle_endpoints hn).1
  have hend : x T ^ 2 = u := by unfold x; rw [h₁]; exact (angle_endpoints hn).2
  have he : score h (x 0) (z 0) (A 0) (B 0) (Y 0) = axialWeight (h^2) (x T^2) := by
    simp [score, hA₀, hB₀, hY₀, hstart, hend]
  rw [he] at hs
  have ht := right_mem_Icc.mpr hT.le
  have hlast := terminal_inequality (hcirc T ht) (hunit T ht) (by rw [hend]; exact ha)
    (hax T ht) hs
  have hq : (1 - A T)/2 = 1 - BornProb (run m σ T) m := by
    rw [show A T = axial N (σ T) (v T) from rfl, h₁, axial,
      leakage_end _ (reduced_normalized hN hσ hT.le), BornProb, marked_amplitude hN m hσ hT.le]
    ring
  rw [hend, hq] at hlast
  exact hlast

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search.Endpoint
