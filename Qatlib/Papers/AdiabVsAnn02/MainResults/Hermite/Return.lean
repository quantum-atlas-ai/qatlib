/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.CutBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Returning localized spin vectors to finite scalar tests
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

/-- Upper loss factor of the cutoff procedure. -/
def loss (ε : ℝ) := (1+ε)^2+(1+ε)*kineticRate*ε

/-- Positive loss factor. -/
theorem loss_pos (he : 0 < ε) : 0 < loss ε := by
  have hh := kinetic_pos
  unfold loss;positivity

/-- Uniform upper cost for every trial on the physical spin. -/
theorem trial_cost (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ) (a : ℝ) (he : 0 < ε) :
    ∀ᶠ n in U, ∃ c, (trialGrid n σ hs).Covers (time a) (shiftBy (time a)) c ∧
      ∀ f, (trialGrid n σ hs).cost c (cut n σ ε f) ≤ loss ε*positiveCost n σ a f := by
  filter_upwards [cut_field hU hs a he,cut_kinetic hU hs he,
    (eventually_ge_atTop 1).filter_mono hU] with n hv hm hn
  obtain ⟨c,hc,ht⟩ := hv
  refine ⟨c,hc,fun f => ?_⟩
  have hh := kinetic_pos
  have ha := mul_le_mul_of_nonneg_left (positive_ge hs hn a f)
    (by positivity : 0 ≤ (1+ε)*kineticRate*ε)
  refine (add_le_add (ht f) (hm f)).trans ?_
  rw [positiveCost] at ha ⊢
  rw [loss]
  linarith only [ha]

/-- Every spin vector produces a trial with controlled capacity and energy
on the same grid, including combinations not chosen beforehand. -/
theorem transfer (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ) (a : ℝ) (he : 0 < ε) :
    ∀ᶠ n in U, ∃ c, (trialGrid n σ hs).Covers (time a) (shiftBy (time a)) c ∧
      ∀ f, Dirichlet n (cut n σ ε f) ∧
        mass₁ n f-2*ε*positiveCost n σ a f ≤ capacity n (cut n σ ε f) ∧
        (trialGrid n σ hs).cost c (cut n σ ε f) ≤ loss ε*positiveCost n σ a f := by
  have hh := ((((spacing_zero hU σ).pow 2).div_const kineticRate).mul_const (loss ε))
  rw [zero_pow (by decide),zero_div,zero_mul] at hh
  filter_upwards [trial_cost hU hs a he,cut_ends hU hs he,hh.eventually (gt_mem_nhds he),
    (eventually_ge_atTop 1).filter_mono hU] with n hv hd hm hn
  obtain ⟨c,hc,ht⟩ := hv
  refine ⟨c,hc,fun f => ⟨hd f,?_,ht f⟩⟩
  have h₁ := cut_mass hs hn he.le a f
  have h₂ := (hc.difference (cut n σ ε f)).trans
    (mul_le_mul_of_nonneg_left (ht f)
      (div_nonneg (sq_nonneg _) kinetic_pos.le))
  have hy := mul_le_mul_of_nonneg_right hm.le
    ((mass₁_nonneg n f).trans (positive_ge hs hn a f))
  rw [← mul_assoc] at h₂
  have hj : jumps n (cut n σ ε f) ≤ ε*positiveCost n σ a f := h₂.trans hy
  rw [capacity]
  linarith only [h₁,hj]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
