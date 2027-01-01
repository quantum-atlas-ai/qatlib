/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Coefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform statements via compact limits of varying grid points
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

variable {α : Type} [Nonempty α]

/-- Choose a witness separately for every sufficiently large size. -/
theorem select {P : ℕ → α → Prop} (h : ∀ᶠ n in l, ∃ i, P n i) :
    ∃ I : ℕ → α, ∀ᶠ n in l, P n (I n) := by
  classical
  let f := fun n => if hh : ∃ i, P n i then Classical.choose hh else Classical.arbitrary α
  refine ⟨f,h.mono ?_⟩
  intro n hn
  unfold f
  rw [dite_eq_left hn]
  exact Classical.choose_spec hn

/-- A statement valid eventually for all moving choices has a uniform size threshold. -/
theorem all_choices {P : ℕ → α → Prop} (h : ∀ I : ℕ → α, ∀ᶠ n in l, P n (I n)) :
    ∀ᶠ n in l, ∀ i, P n i := by
  classical
  have he (n : ℕ) : ∃ i, P n i → ∀ j, P n j := by
    by_cases hn : ∀ i, P n i
    · exact ⟨Classical.arbitrary α,fun _ => hn⟩
    obtain ⟨i,hi⟩ := not_forall.mp hn
    exact ⟨i,fun hh => (hi hh).elim⟩
  choose I hi using he
  exact (h I).mono hi

/-- To prove a claim for all large sizes it suffices to work along
arbitrary ultrafilters tending to infinity. -/
theorem all_limits {P : ℕ → Prop}
    (h : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∀ᶠ n in U, P n) :
    ∀ᶠ n in atTop, P n :=
  Filter.mem_iff_ultrafilter.mpr h

/-- Each bounded choice of real parameters admits a limit in the specified
closed interval along any fixed ultrafilter. -/
theorem compact_limit (h : ∀ᶠ n in U, S n ∈ Set.Icc a b) :
    ∃ s ∈ Set.Icc a b, Tendsto S U (𝓝 s) :=
  isCompact_Icc.ultrafilter_le_nhds' (U.map S) h

/-- Positions of moving sites have limits even at either endpoint. -/
theorem site_limit (hU : (U : Filter ℕ) ≤ atTop) (h : ∀ᶠ n in U, I n ≤ n) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, Tendsto (fun n => position n (I n)) U (𝓝 u) := by
  apply compact_limit
  filter_upwards [h,(eventually_ge_atTop 1).filter_mono hU] with n hi hn
  exact Tracking.position_bounds hn hi

/-- Reciprocal step of the sampling grid vanishes. -/
theorem mesh (hl : l ≤ atTop) (a : ℝ) : Tendsto (fun n : ℕ => a/(n:ℝ)) l (𝓝 0) :=
  (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).mono_left hl

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
