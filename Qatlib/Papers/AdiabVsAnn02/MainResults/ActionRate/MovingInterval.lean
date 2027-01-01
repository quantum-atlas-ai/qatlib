/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform comparisons on intervals with moving endpoints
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

/-- The order of sites passes to the limiting weights. -/
theorem limit_order [l.NeBot]
    (ha : Tendsto (fun n => position n (I n)) l (𝓝 a))
    (hb : Tendsto (fun n => position n (J n)) l (𝓝 b))
    (h : ∀ᶠ n in l, I n ≤ J n) : a ≤ b :=
  le_of_tendsto_of_tendsto ha hb (h.mono fun n hn => position_mono n hn)

/-- Strict order of limits forces strict order of sites. -/
theorem order_limit (ha : Tendsto (fun n => position n (I n)) l (𝓝 a))
    (hb : Tendsto (fun n => position n (J n)) l (𝓝 b)) (hab : a < b) :
    ∀ᶠ n in l, I n < J n :=
  (ha.eventually_lt hb hab).mono fun n hn => lt_of_not_ge fun he => hn.not_ge (position_mono n he)

/-- Verify a whole band of rows by taking the limit of an arbitrary moving row in it. -/
theorem uniform_band {P : ℕ → ℕ → Prop} (hU : (U : Filter ℕ) ≤ atTop)
    (ha : Tendsto (fun n => position n (I n)) U (𝓝 a))
    (hb : Tendsto (fun n => position n (J n)) U (𝓝 b)) (hb' : b < 1)
    (h : ∀ K : ℕ → ℕ, (∀ᶠ n in U, K n ≤ n) → ∀ u ∈ Set.Icc a b,
      Tendsto (fun n => position n (K n)) U (𝓝 u) → ∀ᶠ n in U, P n (K n)) :
    ∀ᶠ n in U, ∀ i, I n ≤ i ∧ i ≤ J n → P n i := by
  apply all_choices
  intro K
  apply Ultrafilter.eventually_imp.mpr
  intro hk
  have hkn : ∀ᶠ n in U, K n ≤ n := by
    filter_upwards [hk,interior_right hU hb' hb] with n hh hn
    exact hh.2.trans hn.le
  obtain ⟨u,_,hu⟩ := site_limit hU hkn
  exact h K hkn u ⟨limit_order ha hu (hk.mono fun _ h => h.1),
    limit_order hu hb (hk.mono fun _ h => h.2)⟩ hu

/-- Either direction of a test suffices for a local comparison. -/
theorem directions {P : ℕ → ℝ → Prop}
    (h : ∀ d, d = 1 ∨ d = -1 → ∀ᶠ n in l, P n d) :
    ∀ᶠ n in l, ∀ d, d = 1 ∨ d = -1 → P n d := by
  filter_upwards [h 1 (Or.inl rfl),h (-1) (Or.inr rfl)] with n hp hm
  rintro d (rfl|rfl)
  · exact hp
  exact hm

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
