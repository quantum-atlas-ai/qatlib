/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DegenerateQ19.MainResults.GreedyPivots

@[expose] public section

/-!
# The early-stop syndrome OSD-0 decoder

[DegenerateQ19], Algorithm 2, can stop scanning the reliability-ordered
columns once the residual syndrome lies in the current span. Working
with a correction to the hard-decision vector lets the missing
syndrome stay fixed while selecting the pivots.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Classical

namespace Qatlib.Papers.DegenerateQ19.MainResults

variable {I R : Type*} [Fintype I] [DecidableEq I]

/-- Stop pivot selection when the remaining syndrome is already attainable. -/
noncomputable def fastPivots (H : Matrix R I (ZMod 2)) (residual : Bits R) :
    List I → Finset I → Finset I
  | [], pivots => pivots
  | i :: rest, pivots =>
    if InPivotSpan H pivots residual then pivots
    else fastPivots H residual rest (addPivot H pivots i)

/-- Early stopping preserves independence and reaches every residual that
the full scan could reach. -/
theorem fast_pivots_spec (H : Matrix R I (ZMod 2)) (residual : Bits R)
    (order : List I) (pivots : Finset I) (hi : PivotIndependent H pivots)
    (hs : InPivotSpan H (greedyPivots H order pivots) residual) :
    PivotIndependent H (fastPivots H residual order pivots) ∧
      InPivotSpan H (fastPivots H residual order pivots) residual := by
  induction order generalizing pivots with
  | nil => exact ⟨hi, hs⟩
  | cons i rest ih =>
    rw [fastPivots]
    split
    · exact ⟨hi, by assumption⟩
    · apply ih
      · unfold addPivot
        split
        · exact hi
        · exact insert_independent H pivots i hi (by assumption)
      · exact hs

/-- The early-stop prefix is a subset of the pivots selected by the full scan. -/
theorem fast_pivots_subset (H : Matrix R I (ZMod 2)) (residual : Bits R)
    (order : List I) (pivots : Finset I) :
    fastPivots H residual order pivots ⊆ greedyPivots H order pivots := by
  induction order generalizing pivots with
  | nil => exact Finset.Subset.rfl
  | cons i rest ih =>
    rw [fastPivots]
    split
    · exact subset_greedy_pivots H (i :: rest) pivots
    · exact ih (addPivot H pivots i)

/-- Every feasible syndrome admits a unique correction on the pivot
prefix found by fast syndrome OSD-0. -/
theorem fast_syndrome_correction (H : Matrix R I (ZMod 2))
    (order : List I) (horder : ∀ i, i ∈ order)
    (s : Bits R) (hs : s ∈ Set.range H.mulVec) (hard : Bits I) :
    ∃! x, PivotSupported (fastPivots H (s - H.mulVec hard) order ∅) x ∧
      H.mulVec x = s - H.mulVec hard := by
  let residual := s - H.mulVec hard
  have hres : residual ∈ Set.range H.mulVec := by
    obtain ⟨v, rfl⟩ := hs
    exact ⟨v - hard, Matrix.mulVec_sub H v hard⟩
  have hinit : PivotIndependent H (∅ : Finset I) :=
    fun x hx _ => funext fun i => hx i (by simp)
  have hscan := fast_pivots_spec H residual order ∅ hinit
    ((greedy_pivots_basis H order horder).spans residual hres)
  obtain ⟨x, hx, hxs⟩ := hscan.2
  refine ⟨x, ⟨hx, hxs⟩, fun y hy => ?_⟩
  apply sub_eq_zero.mp
  refine hscan.1 (y - x) (fun i hi => by simp [hy.1 i hi, hx i hi]) ?_
  rw [Matrix.mulVec_sub, hy.2, hxs, sub_self]

/-- Decode by adding the unique correction on the early-stop pivot prefix. -/
noncomputable def fastSyndromeDecode (H : Matrix R I (ZMod 2))
    (order : List I) (horder : ∀ i, i ∈ order)
    (s : Bits R) (hs : s ∈ Set.range H.mulVec) (hard : Bits I) : Bits I :=
  Classical.choose (fast_syndrome_correction H order horder s hs hard) + hard

/-- Early-stop decoding realizes the input syndrome and retains each
hard-decision bit outside the actual pivot prefix. -/
theorem fast_syndrome_decode_spec (H : Matrix R I (ZMod 2))
    (order : List I) (horder : ∀ i, i ∈ order)
    (s : Bits R) (hs : s ∈ Set.range H.mulVec) (hard : Bits I) :
    H.mulVec (fastSyndromeDecode H order horder s hs hard) = s ∧
      ∀ i, i ∉ fastPivots H (s - H.mulVec hard) order ∅ →
        fastSyndromeDecode H order horder s hs hard i = hard i := by
  have h := (Classical.choose_spec (fast_syndrome_correction H order horder s hs hard)).1
  constructor
  · rw [fastSyndromeDecode, Matrix.mulVec_add, h.2, sub_add_cancel]
  · intro i hi
    change Classical.choose (fast_syndrome_correction H order horder s hs hard) i + hard i = hard i
    rw [h.1 i hi, zero_add]

/-- The fast decoder and full order-zero decoder return the same error vector. -/
theorem fast_syndrome_eq_full (H : Matrix R I (ZMod 2))
    (order : List I) (horder : ∀ i, i ∈ order)
    (s : Bits R) (hs : s ∈ Set.range H.mulVec) (hard : Bits I) :
    fastSyndromeDecode H order horder s hs hard =
      syndromeEncode H (greedyPivots H order ∅) (greedy_pivots_basis H order horder) s hs hard := by
  apply (syndrome_encode_iff H _ _ s hs hard _).mp
  have h := fast_syndrome_decode_spec H order horder s hs hard
  exact ⟨h.1, fun i hi => h.2 i (fun hmem => hi (fast_pivots_subset H _ order ∅ hmem))⟩

end Qatlib.Papers.DegenerateQ19.MainResults
