/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.CrowdTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous control of low Hamming neighbors

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


open scoped Topology

/-- The exceptional probability tends to zero, paying the union over sites only once. -/
theorem crowd_vanish : Tendsto (fun n => chance (largeBasin n)) atTop (𝓝 0) := by
  let a := -((1-Real.log 2)/2)
  have ha : a < 0 := neg_neg_of_pos (half_pos reserve)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos a).le
    (Real.exp_lt_one_iff.mpr ha)
  refine squeeze_zero' (Eventually.of_forall fun n => chance_nn _) ?_ ht
  filter_upwards [quota_log,eventually_gt_atTop 0] with n h hn
  refine (crowd_exp hn).trans ?_
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  unfold a
  linarith

/-- Bit indices leading into the sampled set at a given root. -/
def closeBits (M : Finset (Bits n)) (π : Equiv.Perm (Bits n)) (x : Bits n) :=
  Finset.univ.filter fun i => π.symm (turn i x) ∈ M

/-- Excluding the q event bounds the local count at every vertex. -/
theorem few_neighbors {M : Finset (Bits n)} (h : ¬crowded M k π) (x : Bits n) :
    (closeBits M π x).card < k := by
  by_contra! he
  obtain ⟨J,hj,hc⟩ := Finset.exists_subset_card_eq he
  exact h ⟨x,J,hc,fun _ hi => (Finset.mem_filter.mp (hj hi)).2⟩

/-- No neighbor-count requirement is imposed as a hypothesis on the random draw. -/
theorem basin_neighbors (h : ¬largeBasin n π) (x : Bits n) :
    ((closeBits (basin n) π x).card:ℝ) ≤ 2*Real.sqrt n :=
  (Nat.lt_ceil.mp (few_neighbors h x)).le

/-- Convert rare failure into a probability limit, even as the sample space changes. -/
theorem high_probability {Ω : ℕ → Type} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    {P B : ∀ i, Ω i → Prop}
    (ht : Tendsto (fun i => chance (B i)) atTop (𝓝 0))
    (h : ∀ᶠ i : ℕ in atTop, ∀ w, ¬B i w → P i w) :
    Tendsto (fun i => chance (P i)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun i => 1-chance (B i)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun i => chance_one _)
  filter_upwards [h] with i hi
  rw [← chance_not]
  exact chance_mono hi

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
