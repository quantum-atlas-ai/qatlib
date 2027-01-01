/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Drop
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed statistical change in an exponentially short interval

The second moment is needed only at the earlier, balanced parameter.
The cost drop forces a positive change in the joint measurement of root
and ordinary-bit weight. This avoids a loss proportional to the full
operator norm of the problem cost.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open Filter

private theorem entry (ε x y p : ℝ) (hp : 0 ≤ p) :
    ε^2*(x^2*p-y^2*p) ≤ 16*|x^2-y^2| + ε^4/64*(x^2*p^2) := by
  rcases le_total (x^2) (y^2) with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (sub_nonpos.mpr (mul_le_mul_of_nonneg_right h hp))).trans (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [mul_nonneg (sq_nonneg (ε^2*p-32)) (sub_nonneg.mpr h),
    show 0 ≤ ε^4 * y^2 * p^2 by positivity]

/-- A fixed problem observable drop forces a uniform separation of
probabilities, even though the observable grows with n. -/
theorem separation {ε : ℝ} {x y : Site n → ℝ}
    (hm : ε^2*(∑ z, (x z)^2*(price z)^2) ≤ 1)
    (he : 1/16 ≤ mean x (bushHP n) - mean y (bushHP n)) :
    ε^2/1024 ≤ ∑ z, |(x z)^2-(y z)^2| := by
  have ht := sum_le_sum (s := univ) (fun z _ => entry ε (x z) (y z) _ (price_nonneg z))
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum] at ht
  rw [cost_mean,cost_mean] at he
  linarith only [ht,mul_le_mul_of_nonneg_left hm (sq_nonneg ε),
    mul_le_mul_of_nonneg_left he (sq_nonneg ε),sq_nonneg ε]

/-- For any fixed cap D below one, the entire range of positive
multipliers up to D forces an order-one change of the joint
measurement law in a window of width rⁿ for some r below one. -/
theorem rapid {D : ℝ} (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ r ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ n : ℕ in atTop,
      ∀ d ∈ Set.Ioc (0:ℝ) D, strength n d ≤ n ∧
        ∃ s ∈ Set.Icc (0:ℝ) 1, s+r^n ∈ Set.Icc (0:ℝ) 1 ∧
          ∀ x y, Ground (bushHLam n d s) x → Ground (bushHLam n d (s+r^n)) y →
            θ ≤ ∑ z, |(x z)^2-(y z)^2| := by
  obtain ⟨ε,hε,hh⟩ := ample_margin hD
  obtain ⟨r,hr,hs⟩ := scales hε
  have hp := hε.1
  refine ⟨ε^2/1024,by positivity,r,hr,?_⟩
  filter_upwards [hs,hh] with n hn hd
  intro d hd'
  obtain ⟨hN,hx,m,hm,h₀,hw,hg⟩ := hn
  have hu := hd d hd'.2
  have ht := (weaken hp.le hu).2
  have hδ : r^n ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨pow_pos hr.1 n,pow_le_one₀ hr.1.le hr.2.le⟩
  obtain ⟨s,ha,hb,hl,hc,he⟩ := cost_drop hd'.1 hm h₀ hε hN hu hw hδ hx hg
  exact ⟨ht,s,⟨ha.1,ha.2.le⟩,hb,fun x y hu hv =>
    separation (moment hd'.1.le ht ha hl hε hc hu) (he x y hu hv)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
