/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An exponential comparison against a true optimizing layer

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

variable {S : Set ℝ}

/-- A compact set of nonoptimal layers is separated from the optimal
energy by a fixed positive amount. -/
theorem separated (h : Winner a x) (hc : IsCompact S)
    (hs : S ⊆ Set.Icc (0:ℝ) 1) (hn : ∀ y ∈ S, ¬ Winner a y) :
    ∃ E : ℝ, 0 < E ∧ ∀ y ∈ S, freeEnergySym 3 a x+3*E ≤ freeEnergySym 3 a y := by
  by_cases he : S.Nonempty
  · obtain ⟨y,hy,hm⟩ := hc.exists_isMinOn he (free_cont a).continuousOn
    have hl : freeEnergySym 3 a x < freeEnergySym 3 a y := by
      by_contra! hv
      exact hn y hy ⟨hs hy,fun _ hz => hv.trans (h.2 hz)⟩
    refine ⟨(freeEnergySym 3 a y-freeEnergySym 3 a x)/3,by linarith,?_⟩
    intro z hz
    have ht : freeEnergySym 3 a y ≤ freeEnergySym 3 a z := hm hz
    linarith only [ht]
  exact ⟨1,one_pos,fun y hy => (he ⟨y,hy⟩).elim⟩

/-- The continuum margin survives the uniform finite-size correction
and comparison with the nearest lower lattice point. -/
theorem finite_separation (ha : 0 < a) (h : Winner a x) (hc : IsCompact S)
    (hs : S ⊆ Set.Icc (0:ℝ) 1) (hn : ∀ y ∈ S, ¬ Winner a y) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ n in atTop, ∀ i ≤ n, fraction n i ∈ S →
      finiteEnergy a n (layerNear x n)+E ≤ finiteEnergy a n i := by
  obtain ⟨E,he,hu⟩ := separated h hc hs hn
  refine ⟨E,he,?_⟩
  filter_upwards [nearby ha.le h.1 he,uniform_energy ha.le he] with n hv hw
  intro i hi hS
  linarith only [hu _ hS,hv,(abs_lt.mp (hw i hi)).1]

/-- A normalized energetic difference yields a probability bound
against any existing single layer in the denominator. -/
theorem share_compare (ha : 0 < a) (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n)
    (he : finiteEnergy a n j+E ≤ finiteEnergy a n i) :
    share a n i ≤ exp (-(n:ℝ)*(E/a)) := by
  rw [share,div_le_iff₀ (partition_pos a n)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (weight_le a hj) (exp_pos _).le)
  rw [weight_eq ha hn hi,weight_eq ha hn hj,← exp_add,exp_le_exp]
  rw [← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right ha]
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ))]

/-- Compact sets containing no global optimum have uniformly suppressed
layer probabilities, including when the optimum is not unique. -/
theorem layer_decay (ha : 0 < a) (hc : IsCompact S) (hs : S ⊆ Set.Icc (0:ℝ) 1)
    (hn : ∀ y ∈ S, ¬ Winner a y) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ i ≤ n, fraction n i ∈ S →
      share a n i ≤ exp (-(n:ℝ)*r) := by
  obtain ⟨x,hx⟩ := winner_exists a
  obtain ⟨E,he,hv⟩ := finite_separation ha hx hc hs hn
  refine ⟨E/a,div_pos he ha,?_⟩
  filter_upwards [hv,eventually_gt_atTop 0] with n hu hp
  intro i hi hS
  exact share_compare ha hp hi (layer_le hx.1 n) (hu i hi hS)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
