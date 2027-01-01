/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Loose.Two
public import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.Uniform
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Failure probability of two shots near zero phase
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Loose

open Physical GridBound

open Filter Topology

/-- One measured assignment misses the strictly improved target whenever
it satisfies at most one equation. -/
def miss (γ : ℝ) := ∑ x ∈ bad, measWeight two γ (Real.pi/4) x

/-- The physical single-shot miss mass varies continuously with phase. -/
theorem continuous_miss : Continuous miss :=
  continuous_finsetSum _ fun x _ => continuous_weight _ _ x

/-- At zero phase the probability of two misses is already strictly
larger than the advertised failure limit 1/2. -/
theorem at_zero : miss 0 ^ 2 = 9/16 := by
  simp only [miss,uniform,Finset.sum_const,count_bad,nsmul_eq_mul]
  norm_num

/-- The range used by the paper shrinks to zero with its degree bound. -/
theorem vanishing : Tendsto width atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0:ℝ) < 10))

/-- Every angle in the printed search interval has the same strict sampling
obstruction once the supplied degree bound is sufficiently loose. -/
theorem small_phase : ∀ᶠ D : ℕ in atTop, ∀ γ : ℝ, |γ| ≤ width D → 1/2 < miss γ ^ 2 := by
  have h : ∀ᶠ γ : ℝ in 𝓝 0, 1/2 < miss γ ^ 2 :=
    (continuous_miss.pow 2).continuousAt.eventually
      (lt_mem_nhds (show 1/2 < miss 0 ^ 2 by rw [at_zero]; norm_num))
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [vanishing.eventually (gt_mem_nhds hε)] with D hD γ hg
  exact hball (by simpa [Real.dist_eq] using hg.trans_lt hD)

end Qatlib.Papers.QAOABddOcc14.MainResults.Loose
