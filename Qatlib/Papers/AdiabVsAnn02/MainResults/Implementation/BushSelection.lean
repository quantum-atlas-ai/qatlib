/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All choices of the finite bush minimizer have a common scaled limit

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
variable {D : Grid} {w : ℕ → ℝ}

/-- The uniquely selected offset for the optimized bush gap. -/
def best := Classical.choose unique_offset.exists

/-- The corresponding quadratic coefficient. -/
def target := secondPower*best

/-- The optimized splitting at this offset is the global variational minimum. -/
theorem best_value : splitting best = leading :=
  Classical.choose_spec unique_offset.exists

/-- Its time coordinate in the inverse convention. -/
theorem target_time : time target = best := time_value _

/-- Its value in quadratic coordinates. -/
theorem target_value : Hermite.separation target = leading := by
  rw [separation_eq,target_time,best_value]

/-- Position inside the calibrated window. -/
theorem target_band : Band target := in_band target_value

/-- Uniform convergence with respect to all choices of the finite minimizing time. -/
theorem locations (he : 0 < ε) : ∀ᶠ n in atTop, ∀ s, optimal n s →
    |offset n s-best| < ε := by
  filter_upwards [minimizing_times he] with n hn s hs
  obtain ⟨α,hα,hh⟩ := hn s hs
  rwa [unique_offset.unique hα best_value] at hh

/-- The scaled time of any sequence of minimizers has the same actual limit. -/
theorem selected (hs : ∀ᶠ n in atTop, optimal n (S n)) :
    Tendsto (fun n => offset n (S n)) atTop (𝓝 best) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [locations he,hs] with n hn h
  rw [Real.dist_eq]
  exact hn _ h

/-- Every minimizing time eventually lies in the band where quadratic growth holds. -/
theorem optimal_band :
    ∀ᶠ n in atTop, ∀ s, optimal n s → Band (secondPower*offset n s) := by
  obtain ⟨hl,hu⟩ := SectionTest.near_sample target_value
  have he : Tendsto (fun t : ℝ => secondPower*t) (𝓝 best) (𝓝 target) :=
    tendsto_id.const_mul _
  have hb : ∀ᶠ t in 𝓝 best, Band (secondPower*t) :=
    he.eventually (Icc_mem_nhds (by linarith only [hl] : (0.20308:ℝ) < target)
      (by linarith only [hu] : target < 0.203281))
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp hb
  filter_upwards [locations hε] with n hn s hs
  exact hh (by rw [Real.dist_eq];exact hn _ hs)

/-- Scalar energy cost of every possible finite optimizing displacement. -/
theorem optimal_cost :
    ∀ᶠ n in atTop, ∀ s, optimal n s →
      leading+0.0064*(secondPower*offset n s-target)^2 ≤ splitting (offset n s) := by
  filter_upwards [optimal_band] with n hn s hs
  have hh := growth target_value (hn s hs)
  rwa [separation_eq,time_value] at hh

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
