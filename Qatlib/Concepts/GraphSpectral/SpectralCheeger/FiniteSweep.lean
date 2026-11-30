/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite level sets and weighted medians

The finite layer-cake inequality transfers an indicator inequality to nonnegative functions
by removing their smallest positive level. Weighted medians allow the application to both
halves of a real-valued function on a finite probability space.
-/

namespace Qatlib.Concepts.GraphSpectral.SpectralCheeger

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V]

/-- The mass of a finite set under the given vertex weights. -/
def setMass (π : V → ℝ) (s : Finset V) : ℝ := ∑ x ∈ s, π x

/-- A cut indicator with values zero and one. -/
noncomputable def indicator (s : Finset V) (x : V) : ℝ := by
  classical
  exact if x ∈ s then 1 else 0

/-- Summing an indicator against vertex weights gives the mass of the cut. -/
theorem sum_mul_indicator (π : V → ℝ) (s : Finset V) :
    ∑ x, π x * indicator s x = setMass π s := by
  classical
  calc
    _ = ∑ x, (if x ∈ s then π x else 0) := sum_congr rfl fun x _ => by
      by_cases hx : x ∈ s <;> simp [indicator, hx]
    _ = _ := by rw [← sum_filter]; simp [setMass]

/-- The weighted sum of absolute differences across ordered vertex pairs. -/
def variation (w : V → V → ℝ) (f : V → ℝ) : ℝ := ∑ x, ∑ y, w x y * |f x - f y|

/-- Indicator bounds on subsets of the positive support extend to a nonnegative function.
The weights and constant are fixed throughout the sweep. -/
theorem finite_sweep (π : V → ℝ) (w : V → V → ℝ) (c : ℝ) (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    (hcut : ∀ s : Finset V, (∀ x ∈ s, 0 < f x) →
      c * setMass π s ≤ variation w (indicator s)) :
    c * (∑ x, π x * f x) ≤ variation w f := by
  classical
  generalize hn : (univ.filter fun x => 0 < f x).card = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    let s : Finset V := univ.filter fun x => 0 < f x
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := exists_min_image s f hs
      have hpos : 0 < f a := (mem_filter.mp ha).2
      let g : V → ℝ := fun x => f x - f a * indicator s x
      have hg : ∀ x, 0 ≤ g x := by
        intro x
        by_cases hx : x ∈ s
        · simpa [g, indicator, hx] using sub_nonneg.mpr (hmin x hx)
        · simpa [g, indicator, hx] using hf x
      have hsub : univ.filter (fun x => 0 < g x) ⊆ s := by
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        by_contra hxs
        have hnonpos : f x ≤ 0 := le_of_not_gt (fun hp => hxs (mem_filter.mpr ⟨mem_univ _, hp⟩))
        simp [g, indicator, hxs, not_lt.mpr hnonpos] at hx
      have hlt : (univ.filter fun x => 0 < g x).card < n := by
        rw [← hn]
        apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)
        intro heq
        have ha' : a ∈ univ.filter (fun x => 0 < g x) := by rw [heq]; exact ha
        simp [g, indicator, ha] at ha'
      have hrec := ih _ hlt g hg (fun t ht => hcut t fun x hx =>
        (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ _, ht x hx⟩))).2) rfl
      have hterm (x y : V) : |f x - f y| =
          f a * |indicator s x - indicator s y| + |g x - g y| := by
        have hzero (z : V) (hz : z ∉ s) : f z = 0 :=
          le_antisymm (le_of_not_gt (fun hp => hz (mem_filter.mpr ⟨mem_univ _, hp⟩))) (hf z)
        by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
        · simp [indicator, hx, hy, g, sub_sub_sub_cancel_right]
        · simp [indicator, hx, hy, g, hzero y hy, abs_of_nonneg (hf x),
            abs_of_nonneg (sub_nonneg.mpr (hmin x hx))]
        · simp [indicator, hx, hy, g, hzero x hx, abs_of_nonneg (hf y),
            abs_sub_comm (f a) (f y), abs_of_nonneg (sub_nonneg.mpr (hmin y hy))]
        · simp [indicator, hx, hy, g]
      have hvar : variation w f = f a * variation w (indicator s) + variation w g := by
        unfold variation
        calc
          _ = ∑ x, ∑ y, (f a * (w x y * |indicator s x - indicator s y|) +
              w x y * |g x - g y|) := by
            refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
            rw [hterm]
            ring
          _ = _ := by simp_rw [sum_add_distrib, ← mul_sum]
      have hsum : (∑ x, π x * f x) = f a * setMass π s + ∑ x, π x * g x := by
        rw [← sum_mul_indicator, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        dsimp [g]
        ring
      rw [hvar, hsum, mul_add, mul_left_comm c]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (hcut s fun x hx => (mem_filter.mp hx).2) hpos.le) hrec
    · have hz : f = 0 := by
        funext x
        exact le_antisymm (le_of_not_gt fun hp => hs ⟨x, mem_filter.mpr ⟨mem_univ _, hp⟩⟩)
          (hf x)
      simp [hz, variation]

/-- A finite probability distribution admits a median with at most half of its mass on
each strict side, including when values tie or some vertices have zero mass. -/
theorem exists_weighted_median (π f : V → ℝ)
    (htotal : ∑ x, π x = 1) :
    ∃ m : ℝ, setMass π (univ.filter fun x => f x < m) ≤ 1 / 2 ∧
      setMass π (univ.filter fun x => m < f x) ≤ 1 / 2 := by
  classical
  let lower (t : ℝ) := univ.filter fun x => f x ≤ t
  have hv : (univ : Finset V).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at htotal
    norm_num at htotal
  obtain ⟨b, _, hb⟩ := exists_max_image univ f hv
  let candidates := univ.filter fun x => 1 / 2 ≤ setMass π (lower (f x))
  have hb' : b ∈ candidates := by
    have heq : lower (f b) = univ := by
      ext x
      simp [lower, hb x (mem_univ x)]
    norm_num [candidates, heq, setMass, htotal]
  obtain ⟨a, ha, hmin⟩ := exists_min_image candidates f ⟨b, hb'⟩
  refine ⟨f a, ?_, ?_⟩
  · let s := univ.filter fun x => f x < f a
    change setMass π s ≤ 1 / 2
    by_cases hs : s.Nonempty
    · obtain ⟨d, hd, hmax⟩ := exists_max_image s f hs
      have hda : f d < f a := (mem_filter.mp hd).2
      have hds : lower (f d) = s := by
        ext x
        exact ⟨fun hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans_lt hda⟩,
          fun hx => mem_filter.mpr ⟨mem_univ _, hmax x hx⟩⟩
      by_contra h
      have hd' : d ∈ candidates := mem_filter.mpr ⟨mem_univ _, by
        rw [hds]
        exact (lt_of_not_ge h).le⟩
      exact (not_le_of_gt hda) (hmin d hd')
    · norm_num [setMass, not_nonempty_iff_eq_empty.mp hs]
  · have heq : univ.filter (fun x => f a < f x) = (lower (f a))ᶜ := by
      ext x
      simp [lower, not_le]
    rw [heq]
    have hsplit := sum_add_sum_compl (lower (f a)) π
    rw [htotal] at hsplit
    have hm := (mem_filter.mp ha).2
    unfold setMass at *
    linarith

end Qatlib.Concepts.GraphSpectral.SpectralCheeger
