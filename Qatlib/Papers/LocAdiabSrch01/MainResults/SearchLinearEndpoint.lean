/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchAngle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual accuracy at the linear schedule budget

Eq. (15) of [RolandCerf2002] gives the linear clock a budget of at
least `N/ε`. The ratio of angular speed to gap is proportional to the
cube of the angular cosine. A quadratic correction to the ground axis
therefore has a small derivative in the moving frame. Its variation
is controlled by the change in the angular sine, uniformly in `N`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open GapSchedule
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

open Set

private def linearScore (h x z A B Y : ℝ) :=
  (1 - h^2*x^6/2)*A + (-(3*h^2)*x^5*z)*B + (h*x^3)*Y

private def linearDrift (x z : ℝ) := 15*x^3*z^2 - (5/2)*x^5

private theorem drift_bound {x z : ℝ} (hx : 0 ≤ x) (hc : x^2 + z^2 = 1) :
    |linearDrift x z| ≤ 4 := by
  have hx₁ : x ≤ 1 := by nlinarith [sq_nonneg z]
  have h₁ : x^2*z^2 ≤ 1/4 := by
    nlinarith only [sq_nonneg (x^2-z^2), congrArg (fun r : ℝ => r^2) hc]
  have h₂ : x^3*z^2 ≤ 1/4 := by
    exact (show x^3*z^2 ≤ x^2*z^2 from by
      rw [pow_succ x 2, mul_right_comm]
      exact mul_le_of_le_one_right (by positivity) hx₁).trans h₁
  unfold linearDrift
  rw [abs_le]
  constructor <;> linarith [show x^5 ≤ 1 from pow_le_one₀ hx hx₁, pow_nonneg hx 5,
    show 0 ≤ x^3*z^2 by positivity]

variable {t h g ω : ℝ} {x z A B Y : ℝ → ℝ}

private theorem linear_motion (hω : g*(h*x t^3) = ω)
    (hx : HasDerivAt x (-ω*z t) t) (hz : HasDerivAt z (ω*x t) t)
    (hA : HasDerivAt A (-ω*B t) t) (hB : HasDerivAt B (ω*A t-g*Y t) t)
    (hY : HasDerivAt Y (g*B t) t) :
    HasDerivAt (fun u => linearScore h (x u) (z u) (A u) (B u) (Y u))
      ((ω*x t)*h^2*linearDrift (x t) (z t)*B t) t := by
  have ha := (((hx.fun_pow 6).const_mul (h^2)).div_const 2).const_sub 1
  have hb := ((hx.fun_pow 5).const_mul (-(3*h^2))).mul hz
  have hc := (hx.fun_pow 3).const_mul h
  convert! (((ha.mul hA).add (hb.mul hB)).add (hc.mul hY)) using 1
  norm_num [Pi.mul_apply, linearDrift]
  linear_combination -(B t + 3*h*x t^2*z t*Y t)*hω

private theorem score_increases (hω : 0 ≤ ω) (hx : 0 ≤ x t)
    (hc : x t ^ 2 + z t ^ 2 = 1) (hB : |B t| ≤ 2*h) :
    0 ≤ ω*x t*h^2*linearDrift (x t) (z t)*B t + 8*h^3*(ω*x t) := by
  have h₁ := drift_bound hx hc
  have h₂ : |linearDrift (x t) (z t)*B t| ≤ 4 * (2*h) := by
    rw [abs_mul]
    exact mul_le_mul h₁ hB (abs_nonneg _) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h₂).1
    (by positivity : 0 ≤ ω*x t*h^2)]

private theorem terminal_score {x z A B Y h ε : ℝ}
    (hh : 0 ≤ h) (hs : h ≤ 1/256) (he : h^2 ≤ 4*ε^2)
    (hc : x^2+z^2=1) (hx : x^2 ≤ 1/2)
    (hu : A^2+B^2+Y^2=1)
    (hf : 1 - h^2*x^6/2 ≤ linearScore h x z A B Y + 16*h^3) :
    (1-A)/2 ≤ ε^2 := by
  let b := -(3*h^2)*x^5*z
  let c := h*x^3
  have h₁ : x^6 ≤ 1/8 := by
    rw [show x^6 = (x^2)^3 by ring]
    exact (pow_le_pow_left₀ (sq_nonneg x) hx 3).trans_eq (by norm_num)
  have h₂ : b^2 ≤ 9*h^4 := by
    have hm : x^10 ≤ 1 := by
      rw [show x^10 = (x^2)^5 by ring]
      exact pow_le_one₀ (sq_nonneg x) (by linarith)
    have hl : z^2 ≤ 1 := by linarith [sq_nonneg x]
    calc
      _ = 9*h^4*(x^10*z^2) := by unfold b; ring
      _ ≤ 9*h^4 := mul_le_of_le_one_right (by positivity)
        ((mul_le_of_le_one_right (by positivity) hl).trans hm)
  have h₃ : c^2 ≤ h^2/8 := by
    unfold c
    rw [mul_pow, ← pow_mul]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg h)]
  have hp : 0 ≤ 1-A := by nlinarith [sq_nonneg B, sq_nonneg Y]
  have h₄ : h^2*x^6/2 ≤ 1/100 := by
    have hm := mul_le_mul (pow_le_pow_left₀ hh hs 2) h₁ (by positivity) (by positivity)
    linarith only [hm]
  have h₅ : (1-A)*(1-h^2*x^6/2) ≤ b*B + c*Y + 16*h^3 := by
    unfold linearScore at hf
    unfold b c
    linarith only [hf]
  have h₆ : b*B+c*Y ≤ b^2+c^2+(1-A)/2 := by
    nlinarith only [hu, sq_nonneg (2*b-B), sq_nonneg (2*c-Y), sq_nonneg (1-A)]
  have h₇ := mul_le_mul_of_nonneg_left hs (sq_nonneg h)
  have h₈ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hs 2) (sq_nonneg h)
  linarith only [h₂, h₃, h₅, h₆, h₇, h₈, he, sq_nonneg h, mul_le_mul_of_nonneg_left h₄ hp]

private theorem linear_transport {T : ℝ} {g ω : ℝ → ℝ}
    (hT : 0 < T) (hh : 0 ≤ h) (hs : h ≤ 1/256)
    (hx : ContinuousOn x (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T))
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hY : ContinuousOn Y (Icc 0 T))
    (hc : ∀ t ∈ Icc 0 T, x t ^ 2 + z t ^ 2 = 1)
    (hu : ∀ t ∈ Icc 0 T, A t ^ 2 + B t ^ 2 + Y t ^ 2 = 1)
    (hbound : ∀ t ∈ Icc 0 T, 1-A t ≤ 2*h^2)
    (hinit : A 0 = 1) (he : x 0 ^ 2 = x T ^ 2) (hx₁ : x T ^ 2 ≤ 1/2)
    (hd : ∀ t ∈ Ioo 0 T, 0 ≤ ω t ∧ 0 ≤ x t ∧ g t * (h*x t^3) = ω t ∧
      HasDerivAt x (-ω t*z t) t ∧ HasDerivAt z (ω t*x t) t ∧
      HasDerivAt A (-ω t*B t) t ∧ HasDerivAt B (ω t*A t-g t*Y t) t ∧
      HasDerivAt Y (g t*B t) t) :
    (1-A T)/2 ≤ (h/2)^2 := by
  let F (u) := linearScore h (x u) (z u) (A u) (B u) (Y u) + 8*h^3*z u
  have hcont : ContinuousOn F (Icc 0 T) := by unfold F linearScore; fun_prop
  have hf (t) (ht : t ∈ interior (Icc 0 T)) :
      DifferentiableAt ℝ F t ∧ 0 ≤ deriv F t := by
    have hi := interior_subset ht
    rw [interior_Icc] at ht
    obtain ⟨hω, hxp, hg, hx', hz', hA', hB', hY'⟩ := hd t ht
    have hB : |B t| ≤ 2*h := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*h), sq_abs]
      nlinarith only [hu t hi, hbound t hi, sq_nonneg (A t-1), sq_nonneg (Y t)]
    have hf := (linear_motion hg hx' hz' hA' hB' hY').add (hz'.const_mul (8*h^3))
    exact ⟨hf.differentiableAt, (score_increases hω hxp (hc t hi) hB).trans hf.deriv.ge⟩
  have hi := left_mem_Icc.mpr hT.le
  have ht := right_mem_Icc.mpr hT.le
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hcont
    (fun t ht => (hf t ht).1.differentiableWithinAt)
    (fun t ht => (hf t ht).2) hi ht hT.le
  have hb₀ : B 0 = 0 := by nlinarith [hu 0 hi, sq_nonneg (Y 0)]
  have hy₀ : Y 0 = 0 := by nlinarith [hu 0 hi, sq_nonneg (B 0)]
  have h₀ : linearScore h (x 0) (z 0) (A 0) (B 0) (Y 0) = 1-h^2*x T^6/2 := by
    rw [linearScore, hinit, hb₀, hy₀, show x 0^6 = (x 0^2)^3 by ring, he]
    ring
  have hz₀ : -1 ≤ z 0 := by nlinarith [hc 0 hi, sq_nonneg (x 0)]
  have hzT : z T ≤ 1 := by nlinarith [hc T ht, sq_nonneg (x T)]
  apply terminal_score hh hs (by linarith : h^2 ≤ 4*(h/2)^2) (hc T ht) hx₁ (hu T ht)
  unfold F at hm
  rw [h₀] at hm
  linarith only [hm, mul_le_mul_of_nonneg_left hz₀ (pow_nonneg hh 3),
    mul_le_mul_of_nonneg_left hzT (pow_nonneg hh 3)]

private theorem linear_relation {R T t : ℝ} (hR : 1 < R) :
    let g := gap R (t/T)
    let x := angleCos R (t/T)
    let h := rotationScale (R/T) R
    g * (h*x^3) = angularSpeed ((1/T)/g^2) R := by
  have hp : 0 < R := by linarith
  have hg : 0 < gap R (t/T) := Real.sqrt_pos.mpr (gapSq_pos hR)
  unfold rotationScale angleCos angularSpeed
  dsimp
  have hs : Real.sqrt R ^ 2 = R := Real.sq_sqrt hp.le
  field_simp
  rw [hs]

/-- For sufficiently small `ε`, the original sufficient time `T ≥ N/ε`
in Eq. (15) achieves the target error `ε²` for the actual linear
evolution. The theorem makes no necessity claim for the time budget. -/
theorem linear_sharp_readout (hN : 1 < N) (m : Fin N) {ε T : ℝ}
    (hε : 0 < ε) (hsmall : ε ≤ 1/512) (hT : (N:ℝ)/ε ≤ T) :
    1-ε^2 ≤ BornProb (run m (fun u => u/T) T) m := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  let σ := fun u => u/T
  let v := reducedRun N σ
  let x := fun t => angleCos N (σ t)
  let z := fun t => angleSin N (σ t)
  let A := fun t => axial N (σ t) (v t)
  let B := fun t => lateral N (σ t) (v t)
  let Y := fun t => transverse (v t)
  let g := fun t => gap N (σ t)
  let ω := fun t => angularSpeed ((1/T)/(g t)^2) N
  let h := rotationScale (N/T) N
  have he : (N:ℝ)/T ≤ ε := (div_le_iff₀ ht).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hT)
  have hh : 0 ≤ h := by unfold h rotationScale angularSpeed turnFactor; positivity
  have hs : h^2 = 4 * ((N:ℝ)/T)^2 * (1-1/(N:ℝ)) := scale_sq hn _
  have he' : h^2 ≤ 4*ε^2 := by
    rw [hs]
    refine (mul_le_of_le_one_right (by positivity) (by simp)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) (by norm_num)
  have hmax : h ≤ 1/256 := by nlinarith [pow_le_pow_left₀ hε.le hsmall 2]
  have hc : Continuous σ := by unfold σ; fun_prop
  have h₀ : σ 0 = 0 := zero_div _
  have h₁ : σ T = 1 := div_self ht.ne'
  have hg (t) : 0 < gap N (σ t) := Real.sqrt_pos.mpr (gapSq_pos hn)
  have hgc : Continuous (fun t => gap N (σ t)) := by unfold gap gapSq; fun_prop
  obtain ⟨hsol, hi⟩ := reduced_solves N hc T
  have hv : ContinuousOn v (Icc 0 T) := hsol.continuous
  have hxc : Continuous x := continuous_const.div (continuous_const.mul hgc)
    (fun t => (mul_pos (Real.sqrt_pos.mpr hp) (hg t)).ne')
  have hzc : Continuous z := by
    change Continuous (fun t => Real.sqrt ((N:ℝ)-1)*(2*σ t-1)*x t)
    fun_prop
  have hAc : ContinuousOn A (Icc 0 T) := by
    have hq : ContinuousOn (fun t => leakage N (σ t) (v t)) (Icc 0 T) := by
      unfold leakage
      apply ContinuousOn.div_const
      apply ContinuousOn.sub continuousOn_const
      refine ContinuousOn.div ?_ hgc.continuousOn (fun t _ => (hg t).ne')
      unfold fieldZ fieldX coherence imbalance
      fun_prop
    exact continuousOn_const.sub (hq.const_mul 2)
  have hBc : ContinuousOn B (Icc 0 T) := by
    refine ContinuousOn.div ?_ hgc.continuousOn (fun t _ => (hg t).ne')
    unfold fieldZ fieldX coherence imbalance
    fun_prop
  have hYc : ContinuousOn Y (Icc 0 T) := by unfold Y transverse; fun_prop
  have hcirc (t) (_ : t ∈ Icc 0 T) : x t ^ 2 + z t ^ 2 = 1 := angle_circle hn _
  have hunit (t) (hu : t ∈ Icc 0 T) : A t ^ 2 + B t ^ 2 + Y t ^ 2 = 1 :=
    moving_sphere hn _ (reduced_normalized hN hc hu.1)
  have hbound (t) (hu : t ∈ Icc 0 T) : 1-A t ≤ 2*h^2 := by
    have hl := linear_leakage hN ht hu
    have he : loss N (N/T) = h^2/(1+h^2) := by
      rw [loss, hs, show ((N:ℝ)-1)/N = 1-1/(N:ℝ) by field_simp]
    rw [he] at hl
    have hu := hl.trans (div_le_self (sq_nonneg h) (le_add_of_nonneg_right (sq_nonneg _)))
    change 1 - (1 - 2 * leakage N (σ t) (v t)) ≤ _
    change leakage N (σ t) (v t) ≤ _ at hu
    linarith only [hu]
  have hinit : A 0 = 1 := by
    rw [show A 0 = axial N (σ 0) (v 0) from rfl, h₀, show v 0 = start N from hi,
      axial, leakage_start hN]
    ring
  have hstart : x 0 ^ 2 = 1/(N:ℝ) := by unfold x; rw [h₀]; exact (angle_endpoints hn).1
  have hend : x T ^ 2 = 1/(N:ℝ) := by unfold x; rw [h₁]; exact (angle_endpoints hn).2
  have hx₁ : x T ^ 2 ≤ 1/2 := by
    rw [hend]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN : (2:ℝ) ≤ N)
  have hlast : (1-A T)/2 ≤ (h/2)^2 := by
    refine linear_transport (g := g) (ω := ω) ht hh hmax
      hxc.continuousOn hzc.continuousOn hAc hBc hYc hcirc hunit hbound hinit
      (hstart.trans hend.symm) hx₁ ?_
    intro t hu
    have hd : HasDerivAt σ (localRate ((1/T)/(g t)^2) N (σ t)) t := by
      have hs' : g t^2 = gapSq N (σ t) := Real.sq_sqrt (gapSq_pos hn).le
      rw [localRate, ← hs', div_mul_cancel₀ _ (pow_ne_zero _ (hg t).ne')]
      exact (hasDerivAt_id' t).div_const T
    have hw : 0 ≤ ω t := by unfold ω angularSpeed turnFactor; positivity
    have hx : 0 ≤ x t := by unfold x angleCos; have := hg t; positivity
    obtain ⟨hx', hz'⟩ := angle_motion hn hd
    exact ⟨hw, hx, linear_relation hn, hx', hz', moving_motion hn hd hsol hu⟩
  have hq : (1-A T)/2 = 1 - BornProb (run m σ T) m := by
    rw [show A T = axial N (σ T) (v T) from rfl, h₁, axial,
      leakage_end _ (reduced_normalized hN hc ht.le), BornProb, marked_amplitude hN m hc ht.le]
    ring
  rw [hq] at hlast
  change 1-ε^2 ≤ BornProb (run m σ T) m
  linarith only [hlast, he']

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search
