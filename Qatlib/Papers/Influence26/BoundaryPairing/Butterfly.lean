/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Combinatorics.Hall.Finite
public import Qatlib.Papers.Influence26.InfluenceBound.PointwiseRows

/-!
# Red and yellow subcubes and the wing-respecting permutation

[Turturean2026], Remark 3.10. A butterfly is specified by its tip and its free
coordinate set. Its body is the tip flipped on that set. Hall's theorem gives
the converse from the intersection inequality for every subfamily of tips.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound.Butterfly

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Only the wing-respecting part of the permutation theorem is required. -/
def WingMatching (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (g : Cube ι → Bool) (A : Cube ι → Finset ι),
    (∀ x : Ones g, IsWing g x.1 (A x.1)) → ∃ τ : Equiv.Perm (Ones g),
      ∀ x, A x.1 ⊆ diffSet x.1 (τ x).1

/-- Red points are obtained from the tip by flipping an arbitrary subset of its free coordinates. -/
def Red {I : Type} (tip : I → Cube ι) (A : I → Finset ι) (y : Cube ι) : Prop :=
  ∃ i, ∃ S ⊆ A i, y = flipSet (tip i) S

/-- A yellow point differs from the tip throughout its butterfly's free coordinate set. -/
def Yellow {I : Type} (tip : I → Cube ι) (A : I → Finset ι) (y : Cube ι) : Prop :=
  ∃ i, A i ⊆ diffSet (tip i) y

/-- Reimer's finite butterfly inequality in the equivalent form of an injection from the
distinct tips into the intersection of the two unions of subcubes. -/
def IntersectionBound (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (I : Type) [Fintype I] (tip : I ↪ Cube ι) (A : I → Finset ι),
    Nonempty (I ↪ {y : Cube ι // Red tip A y ∧ Yellow tip A y})

/-- The permutation maps each tip to a distinct red point yellow for the same butterfly. -/
theorem intersection_of_matching (h : WingMatching ι) : IntersectionBound ι := by
  classical
  intro I inst tip A
  let g := fun x => decide (Red tip A x)
  let B := fun x => if h : ∃ i, tip i = x then A h.choose else ∅
  have ht (i : I) : g (tip i) = true := by
    apply decide_eq_true
    exact ⟨i, ∅, empty_subset _, (flipSet_empty _).symm⟩
  have hb (i : I) : B (tip i) = A i := by
    have e : ∃ j, tip j = tip i := ⟨i,rfl⟩
    simp only [B, dite_eq_left e, tip.injective e.choose_spec]
  have hw (x : Ones g) : IsWing g x.1 (B x.1) := by
    intro S hs
    by_cases e : ∃ i, tip i = x.1
    · obtain ⟨i, hi⟩ := e
      apply decide_eq_true
      exact ⟨i, S, by simpa only [← hi, hb] using hs, by rw [hi]⟩
    · have hz : S = ∅ := Finset.subset_empty.mp (by simpa only [B, dite_eq_right e] using hs)
      simpa [hz, flipSet_empty] using x.2
  obtain ⟨τ, hτ⟩ := h g B hw
  let point (i : I) : Ones g := ⟨tip i, ht i⟩
  refine ⟨⟨fun i => ⟨(τ (point i)).1, of_decide_eq_true (τ (point i)).2, i, ?_⟩, ?_⟩⟩
  · simpa only [point, hb] using hτ (point i)
  · intro i j hij
    apply tip.injective
    have hv : (τ (point i)).1 = (τ (point j)).1 :=
      congrArg (fun z : {y : Cube ι // Red tip A y ∧ Yellow tip A y} => z.1) hij
    have he : point i = point j := τ.injective (Subtype.ext hv)
    exact congrArg Subtype.val he

/-- Applying the intersection bound to every subfamily gives Hall's condition inside the ones. -/
theorem matching_of_intersection (h : IntersectionBound ι) : WingMatching ι := by
  classical
  intro g A hw
  let Y (x : Ones g) := univ.filter fun y : Ones g => A x.1 ⊆ diffSet x.1 y.1
  have hall (T : Finset (Ones g)) : T.card ≤ (T.biUnion Y).card := by
    let tips : T ↪ Cube ι := ⟨fun x => x.1.1, fun _ _ he => Subtype.ext (Subtype.ext he)⟩
    obtain ⟨u⟩ := h T tips (fun x => A x.1.1)
    have one (x : T) : g (u x).1 = true := by
      obtain ⟨i,S,hs,he⟩ := (u x).2.1
      rw [he]; exact hw i.1 S hs
    let v (x : T) : Ones g := ⟨(u x).1, one x⟩
    have mem (x : T) : v x ∈ T.biUnion Y := by
      obtain ⟨j,hj⟩ := (u x).2.2
      exact mem_biUnion.mpr ⟨j.1,j.2, mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    let witness (x : T) : T.biUnion Y := ⟨v x, mem x⟩
    have inj : Function.Injective witness := by
      intro i j eq
      apply u.injective
      exact Subtype.ext (congrArg (fun y : T.biUnion Y => y.1.1) eq)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective witness inj
  obtain ⟨τ, hinj, hs⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' Y).mp hall
  exact ⟨Equiv.ofBijective τ hinj.bijective_of_finite, fun x => (mem_filter.mp (hs x)).2⟩

/-- Reimer's intersection inequality is equivalent to the wing condition without the
extra simultaneous coordinate counts. -/
theorem matching_iff_intersection : WingMatching ι ↔ IntersectionBound ι :=
  ⟨intersection_of_matching, matching_of_intersection⟩

/-- The red-yellow inequality holds on the whole Boolean cube. -/
theorem intersection_bound : IntersectionBound ι := by
  apply intersection_of_matching
  intro g A ha
  obtain ⟨τ,hτ,_⟩ := exists_boundary_bijection g A ha
  exact ⟨τ,hτ⟩

end Qatlib.Papers.Influence26.InfluenceBound.Butterfly
