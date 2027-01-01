/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Coefficients
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Shared coefficient estimates for sampling and localization
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- Auxiliary spin potential using the same additive constant as the scalar test. -/
def shiftedField (n : ℕ) (σ a : ℝ) (i : ℕ) := field n σ a i+origin a

/-- Auxiliary quadratic form in the normalization of the scalar test. -/
def positiveCost (n : ℕ) (σ a : ℝ) (f : ℕ → ℝ) :=
  weighted n (shiftedField n σ a) f+kinetic n σ f

/-- Exact effect of including the scalar shift in the cost. -/
theorem adjusted (n : ℕ) (σ a : ℝ) (f : ℕ → ℝ) :
    positiveCost n σ a f = cost n σ a f+origin a*mass₁ n f := by
  simp only [positiveCost,weighted,shiftedField,add_mul,sum_add_distrib,
    cost,mass₁,mul_sum]
  ring

/-- The finite shifted field controls the scaled position at each site. -/
theorem shifted_ge (hs : 0 < σ) (hn : 1 ≤ n) (hi : i ≤ n) (a : ℝ) :
    location n σ i^2+2 ≤ shiftedField n σ a i := by
  rw [shiftedField,field]
  linarith only [potential_bound a (location n σ i),
    mul_nonneg (slope_pos hs).le (error_nonneg hn hi)]

/-- Kinetic energy is nonnegative before any large-size restriction. -/
theorem kinetic_nonneg (hs : 0 < σ) (n : ℕ) (f : ℕ → ℝ) : 0 ≤ kinetic n σ f :=
  sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (slope_pos hs).le (sqrt_nonneg _)) (sq_nonneg _)

/-- Discrete mass is bounded by the shifted potential expectation. -/
theorem mass_le (hs : 0 < σ) (hn : 1 ≤ n) (a : ℝ) (f : ℕ → ℝ) :
    mass₁ n f ≤ weighted n (shiftedField n σ a) f := by
  refine sum_le_sum fun i hi => le_mul_of_one_le_left (sq_nonneg _) ?_
  linarith only [shifted_ge hs hn (Nat.le_of_lt_succ (mem_range.mp hi)) a,
    sq_nonneg (location n σ i)]

/-- Uniform approximation of the two physical coefficients on any bounded
window. The limiting potential may be evaluated at nearby mesh points. -/
theorem uniform (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ) (a R : ℝ)
    (he : 0 < ε) (hy : Tendsto Y U (𝓝 0)) :
    ∀ᶠ n in U, ∀ i, i ≤ n → |location n σ i| ≤ R →
      |intensity n i-kineticRate| ≤ ε ∧
      ∀ y, |y-location n σ i| ≤ Y n →
        |shiftedField n σ a i-(Oscillator.potential (time a) y+shiftBy (time a))| ≤ ε := by
  apply all_choices
  intro I
  by_cases hi : ∀ᶠ n in U, I n ≤ n ∧ |location n σ (I n)| ≤ R
  · obtain ⟨x,_,hx⟩ := compact_limit (hi.mono fun _ h => abs_le.mp h.2)
    have hk := (stiffness hU hs hx).eventually (Metric.ball_mem_nhds _ he)
    have ht : ∀ᶠ n in U, ∀ y, |y-location n σ (I n)| ≤ Y n →
        |field n σ a (I n)-quartic a y| ≤ ε := by
      apply all_choices
      intro Z
      by_cases hz : ∀ᶠ n in U, |Z n-location n σ (I n)| ≤ Y n
      · have hv := (goes_zero hy hz).add hx
        simp only [zero_add] at hv
        have hq : Tendsto Z U (𝓝 x) :=
          hv.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)
        have hc : Continuous (quartic a) := by unfold quartic;fun_prop
        have hu := (field_limit hU hs (hi.mono fun _ h => h.1) hx a).sub
          ((hc.tendsto x).comp hq)
        rw [sub_self] at hu
        have ha := hu.abs
        rw [abs_zero] at ha
        exact (ha.eventually (gt_mem_nhds he)).mono fun _ h _ => h.le
      exact (Ultrafilter.eventually_not.mpr hz).mono fun _ h p => (h p).elim
    filter_upwards [hk,ht] with n h v _ _
    refine ⟨(Real.dist_eq _ _ ▸ Metric.mem_ball.mp h).le,fun y hy => ?_⟩
    rw [← shifted,shiftedField,add_sub_add_right_eq_sub]
    exact v y hy
  exact (Ultrafilter.eventually_not.mpr hi).mono fun _ h p q => (h ⟨p,q⟩).elim

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
