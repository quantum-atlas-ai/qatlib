/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.LowerTail
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Classical overlap barriers along a coupled path

At the first instance a qualifying configuration is compared with
itself. At subsequent instances the witness is any qualifying start
configuration. The overlap gap is a condition on all such classical
pairs. No shared quantum randomness is required.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular

variable {V : Type} [Fintype V]

/-- Absolute spin overlap, with the normalizing number of sites. -/
def overlap (x y : V → Bool) :=
  |∑ v, spin (x v) * spin (y v)| / Fintype.card V

/-- A single string, used twice, gives unit overlap. -/
theorem self_overlap [Nonempty V] (x : V → Bool) : overlap x x = 1 := by
  have hs (v : V) : spin (x v) * spin (x v) = 1 := by cases hv : x v <;> norm_num [spin]
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [overlap,hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    abs_of_pos hn,div_self hn.ne']

variable [DecidableEq V]

/-- Each changed site accounts for at most two units of the
unnormalized overlap, with either sign of the overlap. -/
theorem overlap_drop (x y z : V → Bool) (U : Finset V)
    (h : ∀ v ∉ U, y v = z v) :
    overlap x y - overlap x z ≤ 2 * U.card / Fintype.card V := by
  let f (v : V) := spin (x v) * spin (y v)
  let g (v : V) := spin (x v) * spin (z v)
  have hd : |(∑ v, f v) - ∑ v, g v| ≤ 2 * (U.card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ v, if v ∈ U then (2:ℝ) else 0 := by
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases hv : v ∈ U
        · cases hx : x v <;> cases hy : y v <;> cases hz : z v <;>
            norm_num [f,g,hx,hy,hz,spin,hv]
        · simp [f,g,h v hv,hv]
      _ = _ := by rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
          Finset.sum_const,nsmul_eq_mul,mul_comm]
  have ht := abs_add_le ((∑ v, f v) - ∑ v, g v) (∑ v, g v)
  rw [sub_add_cancel] at ht
  unfold overlap
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr
    (ht.trans (add_le_add_left hd _))) (Nat.cast_nonneg _)

/-- Qualifying strings of B that remain close to some qualifying
string in the initial set A. -/
def linked (A B : Finset (V → Bool)) (b : ℝ) :=
  B.filter fun y => ∃ x ∈ A, b < overlap x y

/-- The classical coupled overlap gap at one pair of instances. -/
def gap (A B : Finset (V → Bool)) (a b : ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, overlap x y ∉ Set.Icc a b

omit [DecidableEq V] in
/-- Every initial string can witness its own membership. -/
theorem linked_start [Nonempty V] (A : Finset (V → Bool)) {b : ℝ} (hb : b < 1) :
    linked A A b = A := by
  ext x
  rw [linked,Finset.mem_filter]
  exact ⟨And.left,fun hx => ⟨hx,x,hx,by rwa [self_overlap]⟩⟩

omit [DecidableEq V] in
/-- The separate small-overlap premise at the other endpoint
eliminates every possible high-overlap witness. -/
theorem linked_end (A B : Finset (V → Bool)) {a b : ℝ} (hab : a ≤ b)
    (he : ∀ x ∈ A, ∀ y ∈ B, overlap x y ≤ a) : linked A B b = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨hy,x,hx,ho⟩ := Finset.mem_filter.mp hy
  exact ho.not_ge ((he x hx y hy).trans hab)

/-- The set of assignments sharing their entire exterior with
some member of A. -/
def extend (U : Finset V) (A : Finset (V → Bool)) :=
  Finset.univ.filter fun z : V → Bool => ∃ y ∈ A, ∀ v ∉ U, y v = z v

private theorem extend_congr (U : Finset V) (A : Finset (V → Bool))
    (x y : V → Bool) (h : ∀ v ∉ U, y v = x v) :
    y ∈ extend U A ↔ x ∈ extend U A := by
  simp only [extend,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨z,hz,he⟩
    exact ⟨z,hz,fun v hv => (he v hv).trans (h v hv)⟩
  · rintro ⟨z,hz,he⟩
    exact ⟨z,hz,fun v hv => (he v hv).trans (h v hv).symm⟩

/-- Equal exterior marginals transmit the mass of close witnesses.
A loss can only be charged to the mass of the next low-score event. -/
theorem transmit (P Q : (V → Bool) → ℝ) (hn : ∀ x, 0 ≤ P x) (hn' : ∀ x, 0 ≤ Q x)
    (A B C : Finset (V → Bool)) (U : Finset V) {a b : ℝ}
    (hg : gap A C a b) (hu : 2 * (U.card : ℝ) / Fintype.card V ≤ b - a)
    (hm : ∀ W : Finset (V → Bool), (∀ x y, (∀ v ∉ U, y v = x v) → (y ∈ W ↔ x ∈ W)) →
      ∑ y ∈ W, P y = ∑ y ∈ W, Q y) :
    ∑ y ∈ linked A B b, P y ≤ (∑ z ∈ linked A C b, Q z) + ∑ z ∈ Cᶜ, Q z := by
  let W := extend U (linked A B b)
  have h₁ : linked A B b ⊆ W :=
    fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,fun _ _ => rfl⟩
  have h₂ : W ⊆ linked A C b ∪ Cᶜ := by
    intro z hz
    obtain ⟨_,y,hy,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨_,x,hx,ho⟩ := Finset.mem_filter.mp hy
    by_cases hc : z ∈ C
    · have hd := (overlap_drop x y z U he).trans hu
      have hlo : a ≤ overlap x z := by linarith
      have hhi : b < overlap x z := lt_of_not_ge fun h =>
        hg x hx z hc (Set.mem_Icc.mpr ⟨hlo,h⟩)
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hc,x,hx,hhi⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_compl.mpr hc))
  have hd : Disjoint (linked A C b) Cᶜ := Finset.disjoint_left.mpr fun _ hx hx' =>
    (Finset.mem_compl.mp hx') (Finset.mem_filter.mp hx).1
  calc
    _ ≤ ∑ y ∈ W, P y := Finset.sum_le_sum_of_subset_of_nonneg h₁ (fun x _ _ => hn x)
    _ = ∑ y ∈ W, Q y := hm W (extend_congr U _)
    _ ≤ ∑ y ∈ linked A C b ∪ Cᶜ, Q y :=
      Finset.sum_le_sum_of_subset_of_nonneg h₂ (fun x _ _ => hn' x)
    _ = _ := Finset.sum_union hd

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular
