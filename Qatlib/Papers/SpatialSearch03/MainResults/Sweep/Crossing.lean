/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.HighRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A bounded-rate interval carrying a definite loss of uniform amplitude

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open ThetaSums

/-- All rates on the remaining interval are controlled by the value
at the crossing and the nonnegative final rate. -/
theorem after_crossing {γ : ℝ → ℝ} {R t a : ℝ} (hm : AntitoneOn γ (Set.Icc 0 t))
    (ha : a ∈ Set.Icc 0 t) (hr : γ a ≤ R) (ht : 0 ≤ γ t) :
    ∀ u ∈ Set.Icc a t, |γ u| ≤ R := by
  intro u hu
  have hx : u ∈ Set.Icc 0 t := ⟨ha.1.trans hu.1,hu.2⟩
  have hy := ht.trans (hm hx (Set.right_mem_Icc.mpr (ha.1.trans ha.2)) hu.2)
  rw [abs_of_nonneg hy]
  exact (hm ha hx hu.1).trans hr

/-- If the rate starts below the threshold the full interval suffices.
Otherwise use a crossing. Successful search still needs to lose a
fixed amount of uniform amplitude after that crossing. -/
theorem crossing_loss [NeZero d] (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    {p R t : ℝ} (ht : 0 ≤ t) (hm : AntitoneOn γ (Set.Icc 0 t)) (hend : 0 ≤ γ t)
    (hp : 0 < p) (hn : 4 ≤ p*(n:ℝ)^d) (hh : p ≤ hit w γ t)
    (hr : 4*latSum1 n d ≤ R) (hR : 0 < R) (hs : 4*(n:ℝ)^2 ≤ p * (R*(n:ℝ)^d)) :
    ∃ a ∈ Set.Icc 0 t, (∀ u ∈ Set.Icc a t, |γ u| ≤ R) ∧
      p/16 ≤ mag (searchState w γ a) 0 - mag (searchState w γ t) 0 := by
  have hx := zero_mode_drop w (searchState_normalized w h t) hh hn
  rcases le_or_gt (γ 0) R with h0|h0
  · have ha := Set.left_mem_Icc.mpr ht
    refine ⟨0,ha,after_crossing hm ha h0 hend,?_⟩
    rw [searchState_start,mag_uniform]
    linarith
  have hy : γ t ≤ R := by
    by_contra! hc
    linarith [uniform_before w h ht hm hr hR hs hc.le]
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc' ht h.continuousOn
    (show R ∈ Set.Icc (γ t) (γ 0) from ⟨hy,h0.le⟩)
  refine ⟨a,ha,after_crossing hm ha he.le hend,?_⟩
  have hz : AntitoneOn γ (Set.Icc 0 a) :=
    hm.mono (Set.Icc_subset_Icc le_rfl ha.2)
  linarith [uniform_before w h ha.1 hz hr hR hs he.ge]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
