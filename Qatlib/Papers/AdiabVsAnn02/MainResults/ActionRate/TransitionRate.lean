/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Minimizer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Joint location and action law for the finite ordered minima in Section 4
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}

/-- Pick actual finite-size minimizers. Their times converge to the scalar
switch and the logarithmic decay at those times is the printed action.
There is no hypothesis on the size-dependent shift of the minimum. -/
theorem transition_rate (hq : 3 ≤ q) :
    ∃ s θ φ, Wells q s θ φ ∧ 0 < instantonAction q s θ φ ∧
      ∃ T : ℕ → ℝ, (∀ n, T n ∈ Set.Icc (0:ℝ) 1 ∧ symGapAt q n (T n) = symGap q n) ∧
      Tendsto T atTop (𝓝 s) ∧
      Tendsto (fun n : ℕ => -log (symGapAt q n (T n))/n) atTop (𝓝 (instantonAction q s θ φ)) := by
  obtain ⟨s,θ,φ,hw,hp,ht⟩ := cubic_rate hq
  choose T hT he using symmetric_attains q
  have hh (n) := And.intro (hT n) (he n)
  refine ⟨s,θ,φ,hw,hp,T,hh,minimizer_limit hw hq (Eventually.of_forall hh),?_⟩
  exact ht.congr' (Eventually.of_forall fun n => by simp only [he n])

/-- The action is also recovered along any balancing-pair sequence. -/
theorem pair_rate (hw : Wells q s θ φ) (hq : 3 ≤ q)
    (hp : ∀ᶠ n in atTop, Pair q n (S n) (X n) (I n) (J n)) :
    Tendsto (fun n : ℕ => -log (symGapAt q n (S n))/n) atTop (𝓝 (instantonAction q s θ φ)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    have hh : max 0 (a/2) < instantonAction q s θ φ/2 :=
      max_lt (half_pos hw.action_pos) (by linarith only [ha])
    obtain ⟨r,hr,hr'⟩ := exists_between hh
    obtain ⟨b,hb,hb'⟩ := exists_between (show a < 2*r by linarith only [(le_max_right _ _).trans_lt hr])
    apply all_limits
    intro U hU
    have he := upper_pair hw hq hU (hp.filter_mono hU) ((le_max_left _ _).trans_lt hr) hr'
    have ht := absorb hU tendsto_const_nhds (show -2*r < -b by linarith only [hb']) 128 5
    filter_upwards [hp.filter_mono hU,(eventually_ge_atTop 3).filter_mono hU,he,ht] with n h hn hu hv
    have hg := log_le_log (symmetric_positive_at hq hn h.1.time.2.le) (hu.trans hv)
    rw [log_exp] at hg
    exact hb.trans_le ((le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr (by linarith only [hg]))
  intro b hb
  filter_upwards [hp,eventually_ge_atTop 3,(tendsto_order.mp (log_rate hw hq)).2 b hb]
    with n h hn hh
  have hg := log_le_log (symmetric_positive hq hn)
    (minimum_le q n ⟨h.1.time.1,h.1.time.2.le⟩)
  exact (div_le_div_of_nonneg_right (neg_le_neg hg) (Nat.cast_nonneg n)).trans_lt hh

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
