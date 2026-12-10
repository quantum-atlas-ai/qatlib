/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.MainResults.GoodCenterProbability
public import Qatlib.Papers.StarCut22.MainResults.ContractionProbability

@[expose] public section

/-!
# The uniform contraction choices of a center sample

Technique 2.1 in [ApersEtAl22] fixes each center, selects a uniform
adjacent center for each other vertex if one exists, and fixes a
vertex with no available center. The options implement these three
cases directly. Fractions derived from the sampled neighborhoods
are exactly the conditional probabilities of crossing the cut.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.StarQuotient.Contraction
open Qatlib.Papers.StarCut22.FixedCenters (uniform_safe_probability)
open scoped BigOperators

namespace Qatlib.Papers.StarCut22.MainResults

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set selected by the center bits. -/
def sampledCenters (ω : V → Bool) : Finset V := Finset.univ.filter fun v => ω v

/-- The legal targets of a vertex after drawing the center set. -/
def centerOptions (U : V → Finset V) (ω : V → Bool) (v : V) : Finset V :=
  if ω v then {v}
  else
    let near := (U v).filter fun u => ω u
    if near.Nonempty then near else {v}

omit [Fintype V] [DecidableEq V] in
/-- Each vertex has at least one legal target, using the singleton
default for centers and unattached vertices. -/
theorem center_options_nonempty (U : V → Finset V) (ω : V → Bool) (v : V) :
    (centerOptions U ω v).Nonempty := by
  unfold centerOptions
  split
  · simp
  · dsimp only
    split
    · assumption
    · simp

/-- A tuple of legal choices gives the actual star contraction. -/
def assignmentOfChoices {G : SimpleGraph V} (U : V → Finset V)
    (hU : ∀ v u, u ∈ U v ↔ G.Adj v u) (ω : V → Bool)
    (pick : (v : V) → ↥(centerOptions U ω v)) : Assignment G where
  centers := sampledCenters ω
  representative := fun v => (pick v).val
  fix_center v hv := by
    have h := (pick v).property
    have hv' : ω v = true := (Finset.mem_filter.mp hv).2
    simpa [centerOptions, hv'] using h
  assign_outside v hv := by
    have hv' : ω v ≠ true := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h := (pick v).property
    simp only [centerOptions, ite_eq_right hv'] at h
    split at h
    · obtain ⟨hn, hc⟩ := Finset.mem_filter.mp h
      exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, (hU v _).mp hn⟩
    · rename_i hnone
      exact Or.inr ⟨Finset.mem_singleton.mp h, fun c hc ha =>
        hnone ⟨c, Finset.mem_filter.mpr ⟨(hU v c).mpr ha, (Finset.mem_filter.mp hc).2⟩⟩⟩

omit [Fintype V] [DecidableEq V] in
private theorem sampled_count_card (U : Finset V) (ω : V → Bool) :
    sampledCount U ω = ((U.filter fun u => ω u).card : ℝ) := by
  unfold sampledCount
  rw [← Finset.sum_filter]
  simp

omit [Fintype V] [DecidableEq V] in
/-- A site's bad-choice fraction equals zero at centers. Everywhere
else it equals its sampled cross-neighbor count divided by its
sampled total, with zero for an empty neighborhood. -/
theorem center_bad_fraction (U : V → Finset V) (ω shore : V → Bool) (v : V) :
    ((Fintype.card {u : ↥(centerOptions U ω v) // shore (u : V) ≠ shore v} : ℝ) /
      Fintype.card ↥(centerOptions U ω v)) =
    if ω v then 0 else
      sampledCount ((U v).filter (fun u => shore u ≠ shore v)) ω / sampledCount (U v) ω := by
  have hcard (A : Finset V) :
      Fintype.card {u : ↥A // shore (u : V) ≠ shore v} =
        (A.filter fun u => shore u ≠ shore v).card := by
    let e : {u : ↥A // shore (u : V) ≠ shore v} ≃ ↥(A.filter fun u => shore u ≠ shore v) :=
      ⟨fun u => ⟨u.val.val, Finset.mem_filter.mpr ⟨u.val.property, u.property⟩⟩,
        fun u => ⟨⟨u.val, (Finset.mem_filter.mp u.property).1⟩, (Finset.mem_filter.mp u.property).2⟩,
        fun u => rfl, fun u => rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_coe _)
  rw [hcard, Fintype.card_coe]
  unfold centerOptions
  by_cases hv : ω v
  · simp [hv]
  · simp only [ite_eq_right hv, sampled_count_card]
    let near := (U v).filter fun u => ω u
    by_cases hnear : near.Nonempty
    · rw [ite_eq_left hnear]
      rw [Finset.filter_filter, Finset.filter_filter]
      simp only [and_comm]
    · rw [ite_eq_right hnear]
      have hzero : (U v).filter (fun u => ω u) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnear
      simp [hzero]

/-- Checking whether a concrete tuple preserves a shore is a
finite conjunction of Boolean comparisons. -/
instance decidableAssignmentSurvives {G : SimpleGraph V} (U : V → Finset V)
    (hU : ∀ v u, u ∈ U v ↔ G.Adj v u) (ω shore : V → Bool)
    (pick : (v : V) → ↥(centerOptions U ω v)) :
    Decidable ((assignmentOfChoices U hU ω pick).Survives shore) :=
  inferInstanceAs (Decidable (∀ v, shore (pick v).val = shore v))

/-- Under the fraction conditions of Lemma 4.6, the actual uniformly
chosen star assignment preserves the designated shore with
probability at least `1/3^12`. -/
theorem sampled_assignment_survival {G : SimpleGraph V} (U : V → Finset V)
    (hU : ∀ v u, u ∈ U v ↔ G.Adj v u) (ω shore : V → Bool)
    (hlocal : ∀ v, sampledCount ((U v).filter (fun u => shore u ≠ shore v)) ω /
      sampledCount (U v) ω ≤ 2/3)
    (htotal : (∑ v, sampledCount ((U v).filter (fun u => shore u ≠ shore v)) ω /
      sampledCount (U v) ω) ≤ 8) :
    (1/3 : ℝ)^12 ≤
      (Fintype.card {pick : (v : V) → ↥(centerOptions U ω v) //
        (assignmentOfChoices U hU ω pick).Survives shore} : ℝ) /
        Fintype.card ((v : V) → ↥(centerOptions U ω v)) := by
  let : ∀ v : V, Nonempty ↥(centerOptions U ω v) := fun v =>
    let ⟨u, hu⟩ := center_options_nonempty U ω v
    ⟨⟨u, hu⟩⟩
  let safe (v : V) (u : ↥(centerOptions U ω v)) : Prop := shore (u : V) = shore v
  have mass (v : V) : 1 - (Fintype.card {u : ↥(centerOptions U ω v) // safe v u} : ℝ) /
      Fintype.card ↥(centerOptions U ω v) =
      if ω v then 0 else sampledCount ((U v).filter (fun u => shore u ≠ shore v)) ω /
        sampledCount (U v) ω := by
    rw [← center_bad_fraction U ω shore v]
    let n := Fintype.card ↥(centerOptions U ω v)
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos.ne' : n ≠ 0)
    have h := Fintype.card_subtype_compl (safe v)
    have hle := Fintype.card_subtype_le (safe v)
    change _ = (Fintype.card {u : ↥(centerOptions U ω v) // ¬ safe v u} : ℝ) / n
    rw [h, Nat.cast_sub hle]
    dsimp only [n] at hn ⊢
    field_simp [hn]
  apply uniform_choices_survival_lower safe
  · intro v
    rw [mass]
    split
    · norm_num
    · exact hlocal v
  · simp_rw [mass]
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) htotal
    split
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num)
        (Finset.sum_nonneg fun _ _ => by split <;> norm_num)
    · rfl

end Qatlib.Papers.StarCut22.MainResults
