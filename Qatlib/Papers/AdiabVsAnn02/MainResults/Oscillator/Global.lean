/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Minimum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An attained positive leading coefficient for the true path minimum
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- There exists a minimizing physical time at every finite size. -/
theorem optimal_exists (n : ℕ) : ∃ s, optimal n s := (BushScale.attained n).1

/-- The scalar coefficient of the minimum gap is attained. This argument
uses the actual optimizing times at diverging finite sizes. -/
theorem leading_attained : ∃ α, splitting α = leading ∧ ∀ y, splitting α ≤ splitting y := by
  choose S hs using optimal_exists
  obtain ⟨α,hα,hm,_,_⟩ := minimizer_limit (Ultrafilter.of_le (atTop : Filter ℕ))
    (Eventually.of_forall hs)
  exact ⟨α,hα,hm⟩

/-- Convergence of the minimum, in units of the total number of spins. -/
theorem minimum_limit :
    Tendsto (fun n => bushGap n/core n) atTop (𝓝 leading) := by
  choose S hs using optimal_exists
  apply at_infinity
  intro U hU
  obtain ⟨_,_,_,_,h⟩ := minimizer_limit hU (Eventually.of_forall hs)
  exact h

/-- All minimizing times have scaled displacements arbitrarily close
to some global minimizer of the limiting quartic splitting. -/
theorem minimizing_times (he : 0 < ε) : ∀ᶠ n in atTop, ∀ s, optimal n s →
    ∃ α, splitting α = leading ∧ |offset n s-α| < ε := by
  apply ActionRate.all_limits
  intro U hU
  apply all_choices
  intro S
  by_cases hs : ∀ᶠ n in U, optimal n (S n)
  · obtain ⟨α,hα,_,ha,_⟩ := minimizer_limit hU hs
    filter_upwards [ha.eventually (Metric.ball_mem_nhds _ he)] with n hn _
    exact ⟨α,hα,by simpa only [Metric.mem_ball,Real.dist_eq] using hn⟩
  exact (Ultrafilter.eventually_not.mpr hs).mono fun _ h p => (h p).elim

/-- The fixed-time coefficient is bounded below by the optimized one. -/
theorem leading_le (α : ℝ) : leading ≤ splitting α := by
  obtain ⟨y,hy,hm⟩ := leading_attained
  exact hy.ge.trans (hm α)

/-- A scalar optimizer yields an explicit asymptotically optimal schedule. -/
theorem fixed_optimum (h : splitting α = leading) :
    Tendsto (fun n => (bushGapAt n (windowAt n α)-bushGap n)/core n)
      atTop (𝓝 0) := by
  simpa only [scaled,h,sub_self,sub_div] using!
    (fixed_offset α).sub minimum_limit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
