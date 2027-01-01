/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Checkpoint
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Endpoints
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A single below-transition equilibrium checkpoint requires exponential time

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

open Annealing

/-- Under any prescribed temperature list the checkpoint event has
nonnegative probability, including when no update has been made. -/
theorem observed_nonneg (hn : 0 < n) (l : List Bath) : 0 ≤ observed n l :=
  sum_nonneg fun z _ => mul_nonneg (law_nonneg (fair_bounds n) z) (endpoint_range hn l z).1

/-- Below coexistence the physical equilibrium probability of the low
event tends to one. -/
theorem target_limit (ha : 0 < a) (hb : a < transition) :
    Tendsto (predicted a) atTop (𝓝 1) := by
  have hx := concentrate_limit ha (isCompact_Icc (a := (0.028:ℝ)) (b := 1))
    (Set.Icc_subset_Icc (by norm_num) le_rfl)
    (fun y hy h => by linarith only [hy.1,h.below hb,point_bounds.1.2])
  have hv := hx.const_sub 1
  rw [sub_zero] at hv
  exact hv.congr' (Eventually.of_forall fun _ => (prediction_eq _ _).symm)

/-- Under any polynomial proposal budget the observed event instead
has probability tending to zero. No monotonicity of the bath is needed. -/
theorem observed_limit (l : ℕ → List Bath) (b k : ℕ)
    (hl : ∀ n, (l n).length ≤ b*n^k) :
    Tendsto (fun n => observed n (l n)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => (255/256:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one k (r := (999/1000:ℝ))
    (by norm_num) (by norm_num)
  have hh := h₁.add (h₂.const_mul (2*b:ℝ))
  rw [mul_zero,add_zero] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact observed_nonneg hn _
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : ((l n).length:ℝ) ≤ (b:ℝ)*(n:ℝ)^k := by exact_mod_cast hl n
  apply (observed_bound hn (l n)).trans
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ 2*(999/1000:ℝ)^n)).trans_eq (by ring))

/-- A fixed event separates the two actual distributions with a
probability gap tending to the maximum possible value. -/
theorem mismatch (ha : 0 < a) (hb : a < transition) (l : ℕ → List Bath) (b k : ℕ)
    (hl : ∀ n, (l n).length ≤ b*n^k) :
    Tendsto (fun n => predicted a n-observed n (l n)) atTop (𝓝 1) := by
  simpa only [sub_zero] using (target_limit ha hb).sub (observed_limit l b k hl)

/-- Even matching the probability of this single event to error 1/4 at
a fixed below-transition checkpoint costs exponentially many updates. -/
theorem checkpoint_time (ha : 0 < a) (hb : a < transition) :
    ∀ᶠ n : ℕ in atTop, ∀ l : List Bath, |predicted a n-observed n l| ≤ 1/4 →
      1/8*(1000/999:ℝ)^n ≤ l.length := by
  have h : Tendsto (fun n : ℕ => (255/256:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop 0,h.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/4)),(target_limit ha hb).eventually (lt_mem_nhds
    (by norm_num : (3:ℝ)/4 < 1))] with n hn hs hp
  intro l hl
  change (255/256:ℝ)^n < 1/4 at hs
  change 3/4 < predicted a n at hp
  rw [show (1000/999:ℝ) = (999/1000:ℝ)⁻¹ by norm_num,inv_pow,← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  linarith only [observed_bound hn l,(abs_le.mp hl).2,hp,hs]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
