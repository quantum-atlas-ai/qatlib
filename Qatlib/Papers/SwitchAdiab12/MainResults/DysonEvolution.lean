/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# The actual time-ordered evolution in a Banach algebra

To construct the propagator in [ElgartHagedorn2012SwitchAdiab, (II.7)],
we sum the ordered iterated integrals. A factorial estimate holds on
each compact time interval. Only continuity of the generator is needed,
and the multiplication is allowed to be noncommutative.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Dyson

open Set MeasureTheory

open scoped Interval Topology

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- The order n integral from zero to time t with later generators multiplying
on the left for positive time. Negative times use oriented integrals. -/
def term (J : ℝ → B) : ℕ → ℝ → B
  | 0 => fun _ => 1
  | n + 1 => fun t => ∫ s in (0 : ℝ)..t, J s * term J n s

/-- The fundamental solution at time t obtained by summing all ordered integrals. -/
def evolution (J : ℝ → B) (t : ℝ) : B := ∑' n, term J n t

variable {J : ℝ → B}

private theorem integral_derivative {F : ℝ → B} (h : Continuous F) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, F s) (F t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

private theorem continuous_term (hJ : Continuous J) (n : ℕ) : Continuous (term J n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_iff_continuousAt.mpr fun t =>
      (integral_derivative (hJ.fun_mul ih) t).continuousAt

/-- On an interval from −T to T where the generator has norm at most M,
the nth ordered integral is bounded by the nth term of the exponential
series at M times the elapsed absolute time, scaled by the norm of the identity. -/
theorem term_bound (hJ : Continuous J) {M T : ℝ} (hM : 0 ≤ M)
    (h : ∀ s ∈ Icc (-T) T, ‖J s‖ ≤ M) (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-T) T) :
    ‖term J n t‖ ≤ ‖(1 : B)‖ * ((M * |t|) ^ n / n.factorial) := by
  induction n generalizing t with
  | zero => simp [term]
  | succ n ih =>
    let C := ‖(1 : B)‖ * (M ^ (n + 1) / n.factorial)
    have h₀ : (0 : ℝ) ∈ Icc (-T) T := by
      rcases ht with ⟨hl, hu⟩
      exact ⟨by linarith, by linarith⟩
    have hg : Continuous (fun s : ℝ => C * |s - 0| ^ n) := by fun_prop
    rw [term]
    calc
      _ ≤ ∫ s in Ι (0 : ℝ) t, ‖J s * term J n s‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ s in Ι (0 : ℝ) t, C * |s - 0| ^ n := by
        refine setIntegral_mono_on
          (((hJ.fun_mul (continuous_term hJ n)).norm.intervalIntegrable _ _).def')
          (hg.intervalIntegrable _ _).def' measurableSet_uIoc ?_
        intro s hs
        have hs' := uIcc_subset_Icc h₀ ht (uIoc_subset_uIcc hs)
        refine (norm_mul_le _ _).trans ((mul_le_mul (h s hs') (ih s hs') (norm_nonneg _) hM).trans ?_)
        rw [sub_zero, mul_pow]
        unfold C
        rw [pow_succ]
        exact le_of_eq (by ring)
      _ = _ := by
        rw [MeasureTheory.integral_const_mul, integral_pow_abs_sub_uIoc,
          sub_zero, mul_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        unfold C
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

private theorem common_bound (hJ : Continuous J) (T : ℝ) (ht : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ s ∈ Icc (-T) T, ‖J s‖ ≤ M) ∧
    ∀ n s, s ∈ Icc (-T) T →
      ‖term J n s‖ ≤ ‖(1 : B)‖ * ((M * T) ^ n / n.factorial) := by
  obtain ⟨M, h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-T) T) hJ.continuousOn
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0 ⟨neg_nonpos.mpr ht, ht⟩)
  refine ⟨M, hM, h, fun n s hs => (term_bound hJ hM h n s hs).trans ?_⟩
  have hb : |s| ≤ T := abs_le.mpr hs
  gcongr

/-- The ordered series converges in norm at every real time for continuous J. -/
theorem summable (hJ : Continuous J) (t : ℝ) : Summable fun n => term J n t := by
  obtain ⟨M, _, _, h⟩ := common_bound hJ |t| (abs_nonneg t)
  exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial (M * |t|)).mul_left ‖(1 : B)‖)
    (fun n => h n t (abs_le.mp le_rfl))

/-- At the initial time the ordered evolution is the identity. -/
theorem at_zero (hJ : Continuous J) : evolution J 0 = 1 := by
  rw [evolution, (summable hJ 0).tsum_eq_zero_add]
  simp [term]

/-- The convergent series solves U′(t) = J(t)U(t) at every time. -/
theorem derivative (hJ : Continuous J) (t : ℝ) :
    HasDerivAt (evolution J) (J t * evolution J t) t := by
  let T := |t| + 1
  have ht : |t| < T := by unfold T; linarith
  have hT : 0 < T := lt_of_le_of_lt (abs_nonneg t) ht
  obtain ⟨M, hM, hj, h⟩ := common_bound hJ T hT.le
  let u (n : ℕ) := M * (‖(1 : B)‖ * ((M * T) ^ n / n.factorial))
  have hu : Summable u :=
    ((Real.summable_pow_div_factorial (M * T)).mul_left ‖(1 : B)‖).mul_left M
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun n => term J (n + 1))
    (g' := fun n s => J s * term J n s) (t := Ioo (-T) T) hu isOpen_Ioo
    isPreconnected_Ioo (fun n y _ => integral_derivative (hJ.fun_mul (continuous_term hJ n)) y)
    (fun n y hy => by
      have hy' := Ioo_subset_Icc_self hy
      exact (norm_mul_le _ _).trans (mul_le_mul (hj y hy') (h n y hy') (norm_nonneg _) hM))
    (show (0 : ℝ) ∈ Ioo (-T) T from ⟨neg_lt_zero.mpr hT, hT⟩)
    (by simp [term]) (show t ∈ Ioo (-T) T from abs_lt.mp ht)
  have he : evolution J = fun s => 1 + ∑' n, term J (n + 1) s :=
    funext fun s => (summable hJ s).tsum_eq_zero_add
  rw [(summable hJ t).tsum_mul_left] at hd
  rw [show J t * evolution J t = J t * ∑' n, term J n t from rfl, he]
  exact hd.const_add 1

end Qatlib.Papers.SwitchAdiab12.MainResults.Dyson
