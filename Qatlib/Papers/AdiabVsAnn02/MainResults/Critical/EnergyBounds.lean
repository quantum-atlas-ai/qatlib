/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-sided control of energy relative to low physical layers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}

/-- On a low layer the potential cannot exceed the normalized ground cost
except for the explicitly controlled remainder. -/
theorem Low.estimate (hi : Low U S X I) (h : Scale U D) (A : ℕ → ℝ) :
    ∀ᶠ n in U, potential S D A I n ≤ cost S D A X n+uniformError n (S n)/D n := by
  filter_upwards [hi,h.positive] with n hn hd
  rw [potential,cost,← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hn.2]) hd.le

/-- A limit-independent potential upper bound at a moving low layer. -/
theorem Low.ceiling (hi : Low U S X I) (h : Scale U D) (hs : Tendsto S U (𝓝 s)) (ht : s < 1)
    (hu : Upper U S D A X) : ∃ r : ℝ, ∀ᶠ n in U, potential S D A I n ≤ r := by
  obtain ⟨r,hr⟩ := hu
  refine ⟨r+1,?_⟩
  filter_upwards [hr,hi.estimate h A,(h.error hs ht).eventually (gt_mem_nhds zero_lt_one)]
    with n hh he hp
  exact he.trans (add_le_add hh hp.le)

/-- A bounded local potential on one low layer supplies a lower energy bound,
and hence a two-sided estimate once a trial upper estimate is known. -/
theorem Low.both (hi : Low U S X I) (h : Scale U D) (hs : Tendsto S U (𝓝 s)) (ht : s < 1)
    (hu : Upper U S D A X) (hp : Limited U (potential S D A I)) :
    Limited U (cost S D A X) := by
  obtain ⟨r,hr⟩ := hu
  obtain ⟨t,ht'⟩ := hp
  refine ⟨max (t+1) r,?_⟩
  filter_upwards [hr,ht',hi.estimate h A,(h.error hs ht).eventually (gt_mem_nhds zero_lt_one)]
    with n hn hh he hf
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
    (by linarith only [(abs_le.mp hh).1,he,hf]),hn.trans (le_max_right _ _)⟩

/-- The scaled excess at each moving row near a localized low layer is bounded. -/
theorem Scale.excess (h : Scale U D) (g : Setup U S X) (hs : Tendsto S U (𝓝 s)) (ht : s < 1)
    (ha : Tendsto A U (𝓝 a)) (hu : a ∈ Set.Ioo (0:ℝ) 1)
    (he : Limited U (cost S D A X)) (hp : LocalPotential U S D A)
    (hi : ∀ᶠ n in U, I n ≤ n) (hz : Limited U (coord D A I)) (C : ℕ → Fin 2) :
    Limited U (fun n => (site n (I n) (S n) (C n)-energy n (S n) (X n))/D n) := by
  have hh := h.site_error hs ht g hi (h.position ha hz) hu C
  apply (((limited hh).add (hp I hi hz)).sub he).congr
  filter_upwards with n
  rw [potential,cost]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
