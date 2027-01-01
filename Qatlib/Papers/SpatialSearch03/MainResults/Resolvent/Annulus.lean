/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Boxes
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Momenta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differences of nested momentum boxes and their volumes

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {s r : ℕ}

theorem box_mem_iff (hr : r ≤ n) (m : V n d) :
    m ∈ positiveBox n d r ↔ ∀ i, (m i).val < r := by
  refine ⟨fun hm => box_val hr hm,fun h => mem_image.mpr ?_⟩
  refine ⟨fun i => ⟨(m i).val,h i⟩,mem_univ _,?_⟩
  funext i
  exact ZMod.natCast_zmod_val _

theorem box_mono (n d : ℕ) [NeZero n] (hs : s ≤ r) (hr : r ≤ n) :
    positiveBox n d s ⊆ positiveBox n d r := by
  intro m hm
  exact (box_mem_iff hr m).mpr fun i => (box_val (hs.trans hr) hm i).trans_le hs

/-- One shell in a positive orthant, including points on its coordinate faces. -/
def layer (n d s : ℕ) := positiveBox n d (s+1) \ positiveBox n d s

theorem layer_rest (hs : s < n) (h : 0 < s) : layer n d s ⊆ rest n d := by
  intro m hm
  apply mem_erase.mpr
  refine ⟨?_,mem_univ _⟩
  intro he
  exact (mem_sdiff.mp hm).2 ((box_mem_iff hs.le m).mpr (by simp [he,h]))

theorem layer_card (hs : s < n) (d : ℕ) :
    (layer n d s).card = (s+1)^d - s^d := by
  rw [layer,card_sdiff_of_subset (box_mono n d (Nat.le_succ s) hs),
    positiveBox_card _ hs,positiveBox_card _ hs.le]

theorem layer_four (hs : s < n) : (s:ℝ)^3 ≤ (layer n 4 s).card := by
  rw [layer_card hs,Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ s) 4)]
  push_cast
  linarith [show 0 ≤ (s:ℝ)^3 by positivity,sq_nonneg (s : ℝ),Nat.cast_nonneg (α := ℝ) s]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
