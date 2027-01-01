/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Vanishing error requires a growing query multiplier

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

open Filter Topology Real Asymptotics

variable {F : ℕ → ℝ} {Q : ℕ → ℕ}

/-- Along any sequence of rare targets the product of target weight and
query budget must diverge. A constant multiplier does not suffice. -/
theorem reliable_iff (hz : Tendsto F atTop (𝓝 0)) (hp : ∀ᶠ j in atTop, 0 ≤ F j) :
    Tendsto (fun j => miss (F j) (Q j)) atTop (𝓝 0) ↔
      Tendsto (fun j => (Q j : ℝ) * F j) atTop atTop := by
  have hu : ∀ᶠ j in atTop, F j < 1/2 := hz.eventually (gt_mem_nhds (by norm_num))
  constructor
  · intro he
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hp,hu,he.eventually (gt_mem_nhds (exp_pos (-(4*a+1))))]
      with j h₀ h₁ hj
    have ht := exp_lt_exp.mp ((necessary h₀ h₁.le (Q j)).trans_lt hj)
    linarith
  · intro hq
    have ht : Tendsto (fun j => -((2*(Q j:ℝ)+1)*F j)) atTop atBot := by
      refine tendsto_atBot.2 fun a => ?_
      filter_upwards [hp,(tendsto_atTop.1 hq) (-a/2)] with j h₁ h₂
      linarith only [h₁,h₂]
    refine squeeze_zero' ?_ ?_ (tendsto_exp_atBot.comp ht)
    · filter_upwards [hu] with j h₁
      exact pow_nonneg (by linarith : 0 ≤ 1 - F j) _
    · filter_upwards [hp,hu] with j h₀ h₁
      exact (exponential h₀ (by linarith) (Q j)).2

/-- Explicit conflict between a vanishing error and a uniform O(1/f)
maximum budget, even after correcting the printed exponential's sign. -/
theorem incompatible (hz : Tendsto F atTop (𝓝 0)) (hp : ∀ᶠ j in atTop, 0 < F j)
    (he : Tendsto (fun j => miss (F j) (Q j)) atTop (𝓝 0)) :
    ¬ (fun j => (Q j:ℝ)) =O[atTop] (fun j => 1 / F j) := by
  intro hb
  obtain ⟨c,hc⟩ := isBigO_iff.mp hb
  have hd := (reliable_iff hz (hp.mono fun _ h => h.le)).mp he
  obtain ⟨j,hj,hb',ht⟩ := (hp.and (hc.and (hd.eventually (eventually_gt_atTop c)))).exists
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Q j)),
    abs_of_pos (one_div_pos.mpr hj),
    ← mul_div_assoc,mul_one] at hb'
  exact ht.not_ge ((le_div_iff₀ hj).mp hb')

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
