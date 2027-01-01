/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ReadoutCone

@[expose] public section

/-!
# Size of a QITE readout cone at bounded depth

Chronologically ordered gates that meet on a wire must have strictly
increasing layer labels. The gates on disjoint wires need no ordering
relation. Each reverse step through a layer can spread the test by
at most one gate diameter.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LayerGeometry

open Qatlib.Papers.QImagTime19.MainResults.LatticeSupport
open Qatlib.Papers.QImagTime19.MainResults.BackwardTest
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone

variable {N d : ℕ} {p : Fin N ↪ (Fin d → ℤ)} {T : ℕ → Finset (Fin N)}
    {L b D : ℕ} {level : ℕ → ℕ}

/-- The integer label of every gate lies below b. Overlapping gates
respect chronological order. -/
def Layered (T : ℕ → Finset (Fin N)) (L b : ℕ) (level : ℕ → ℕ) : Prop :=
  (∀ t < L, level t < b) ∧
  ∀ i j, i < j → j < L → ∀ x ∈ T i, x ∈ T j → level i < level j

/-- A layer visits any original physical site at most once. -/
theorem visit_bound (hl : Layered T L b level)
    {S : ℕ → Finset (Fin N)} (hs : ∀ t < L, S t ⊆ T t) (x : Fin N) :
    visits S L x ≤ b := by
  let V := (Finset.range L).filter fun t => x ∈ S t
  have he (t : ℕ) (ht : t ∈ V) : t < L ∧ x ∈ T t := by
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp ht
    exact ⟨Finset.mem_range.mp h, hs t (Finset.mem_range.mp h) h'⟩
  suffices V.card ≤ (Finset.range b).card by simpa [visits,V] using this
  apply Finset.card_le_card_of_injOn level
  · exact fun t ht => Finset.mem_range.mpr (hl.1 t (he t ht).1)
  · intro i hi j hj hij
    obtain ⟨hi',hxi⟩ := he i hi
    obtain ⟨hj',hxj⟩ := he j hj
    rcases lt_trichotomy i j with h | h | h
    · exact ((hl.2 i j h hj' x hxi hxj).ne hij).elim
    · exact h
    · exact ((hl.2 j i h hi' x hxj hxi).ne hij.symm).elim

/-- A diameter bound need only be checked on actual pairs in a gate. -/
def Diameter (p : Fin N ↪ (Fin d → ℤ)) (S : Finset (Fin N)) (D : ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, manhattan (p i) (p j) ≤ D

theorem triangle (x y z : Fin d → ℤ) : manhattan x z ≤ manhattan x y + manhattan y z := by
  unfold manhattan
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by omega

theorem symmetric (x y : Fin d → ℤ) : manhattan x y = manhattan y x := by
  exact Finset.sum_congr rfl fun a _ => by omega

/-- Enlarging a term by a radius on both ends adds two integer radii. -/
theorem diameter_ball {S : Finset (Fin N)} (hs : Diameter p S D) (v : ℝ) :
    Diameter p (neighborhood p S v) (D + 2 * ⌊v⌋₊) := by
  intro i hi j hj
  obtain ⟨a,ha,hia⟩ := mem_neighborhood.mp hi
  obtain ⟨b,hb,hjb⟩ := mem_neighborhood.mp hj
  have h₁ := Nat.le_floor hia
  have h₂ := Nat.le_floor hjb
  have h₃ := triangle (p i) (p a) (p j)
  have h₄ := triangle (p a) (p b) (p j)
  rw [symmetric (p b) (p j)] at h₄
  have h₅ := hs a ha b hb
  omega

private theorem reaches (hl : Layered T L b level) (hd : ∀ t < L, Diameter p (T t) D)
    (R : Finset (Fin N)) (l : ℕ) (h : l ≤ L) (X : Finset (Fin N))
    (hx : ∀ x ∈ X, ∃ y ∈ R, manhattan (p x) (p y) ≤ b * D ∧
      ∀ i < l, x ∈ T i → manhattan (p x) (p y) ≤ (b - (level i + 1)) * D) :
    ∀ x ∈ cone T l X, ∃ y ∈ R, manhattan (p x) (p y) ≤ b * D := by
  induction l generalizing X with
  | zero =>
    intro x hmem
    obtain ⟨y,hy,he,_⟩ := hx x hmem
    exact ⟨y,hy,he⟩
  | succ l ih =>
    rw [cone]
    apply ih (by omega)
    intro x hmem
    by_cases hin : x ∈ X
    · obtain ⟨y,hy,he,hg⟩ := hx x hin
      exact ⟨y,hy,he,fun i hi => hg i (by omega)⟩
    have dis : ¬ Disjoint X (T l) := by
      intro hdis
      simp [prior, hdis, hin] at hmem
    rw [prior, ite_eq_right dis] at hmem
    have hxt := (Finset.mem_union.mp hmem).resolve_left hin
    obtain ⟨z,hz,hzt⟩ := Finset.not_disjoint_iff.mp dis
    obtain ⟨y,hy,_,hg⟩ := hx z hz
    have hs := hl.1 l h
    have hb : manhattan (p x) (p y) ≤ (b - level l) * D := by
      refine (triangle _ (p z) _).trans ?_
      refine (Nat.add_le_add (hd l h _ hxt _ hzt) (hg l (by omega) hzt)).trans ?_
      rw [show b - level l = (b - (level l + 1)) + 1 by omega, Nat.add_mul, one_mul, add_comm]
    refine ⟨y,hy,hb.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)),?_⟩
    intro i hi hxi
    have hp := hl.2 i l hi h x hxi hxt
    exact hb.trans (Nat.mul_le_mul_right _ (by omega))

/-- The whole backward cone lies inside the bD-neighborhood. -/
theorem containment (hl : Layered T L b level) (hd : ∀ t < L, Diameter p (T t) D)
    (R : Finset (Fin N)) : cone T L R ⊆ neighborhood p R (↑(b * D : ℕ)) := by
  have h := reaches hl hd R L le_rfl R
    (fun x hx => ⟨x,hx,by simp [manhattan],by simp [manhattan]⟩)
  intro x hx
  obtain ⟨y,hy,he⟩ := h x hx
  exact mem_neighborhood.mpr ⟨y,hy,Nat.cast_le.mpr he⟩

/-- A volume bound for every final region, including a disconnected one. -/
theorem volume (hl : Layered T L b level) (hd : ∀ t < L, Diameter p (T t) D)
    (R : Finset (Fin N)) :
    (cone T L R).card ≤ R.card * (2 * (b * D) + 1) ^ d := by
  have h := Finset.card_le_card (containment hl hd R)
  simpa only [Nat.floor_natCast] using h.trans (neighborhood_card _ _ _)

end Qatlib.Papers.QImagTime19.MainResults.LayerGeometry
