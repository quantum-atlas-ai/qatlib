/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LocalPreparation
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Distinguishing spatial depth from the serial count of two-site gates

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


/-- An update which can mix only one pair of sites. Arbitrary diagonal
entries are allowed. Neither unitarity nor adjacency is needed for the bound. -/
def SinglePair (U : Matrix (V n d) (V n d) ℂ) : Prop :=
  ∃ a b : V n d, ∀ x y, U x y ≠ 0 → x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def occupied (ψ : QState (V n d)) := univ.filter fun x => ψ x ≠ 0

theorem new_site_source (U : Matrix (V n d) (V n d) ℂ) (ψ : QState (V n d))
    {x : V n d} (h : x ∈ occupied (U *ᵥ ψ) \ occupied ψ) :
    ψ x = 0 ∧ ∃ y, y ≠ x ∧ U x y ≠ 0 ∧ ψ y ≠ 0 := by
  simp only [mem_sdiff,occupied,mem_filter,mem_univ,true_and,not_not] at h
  refine ⟨h.2,?_⟩
  by_contra! hh
  apply h.1
  refine sum_eq_zero fun y _ => ?_
  by_cases hy : y = x
  · simp [hy,h.2]
  by_cases hu : U x y = 0
  · simp [hu]
  · simp [hh y hy hu]

theorem single_pair_growth {U : Matrix (V n d) (V n d) ℂ} (hU : SinglePair U)
    (ψ : QState (V n d)) : #(occupied (U *ᵥ ψ)) ≤ #(occupied ψ) + 1 := by
  obtain ⟨a,b,h⟩ := hU
  let old := occupied ψ
  let new := occupied (U *ᵥ ψ)
  have hg : #(new \ old) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx0,u,hu,hxu,hu0⟩ := new_site_source U ψ hx
    obtain ⟨hy0,v,hv,hyv,hv0⟩ := new_site_source U ψ hy
    rcases (h x u hxu).resolve_left (Ne.symm hu) with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      rcases (h y v hyv).resolve_left (Ne.symm hv) with ⟨h3,h4⟩|⟨h3,h4⟩ <;>
      first | exact h1.trans h3.symm | exact (hu0 (by rw [h2,← h3,hy0])).elim
  have ht : new ⊆ old ∪ (new \ old) := by
    intro x hx
    by_cases he : x ∈ old
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,he⟩)
  exact (card_le_card ht).trans ((card_union_le _ _).trans (Nat.add_le_add_left hg _))

theorem serial_growth (L : List (Matrix (V n d) (V n d) ℂ))
    (h : ∀ U ∈ L, SinglePair U) (ψ : QState (V n d)) :
    #(occupied (L.foldl (fun v U => U *ᵥ v) ψ)) ≤ #(occupied ψ) + L.length := by
  induction L generalizing ψ with
  | nil => simp
  | cons U L ih =>
    have he := ih (fun u hu => h u (List.mem_cons_of_mem U hu)) (U *ᵥ ψ)
    have hu := single_pair_growth (h U (by simp)) ψ
    rw [List.foldl_cons,List.length_cons]
    exact he.trans ((Nat.add_le_add_right hu _).trans (by omega))

/-- If gates are serialized one edge at a time, preparing the same state
requires at least N−1 updates, even allowing long-range edges. -/
theorem serial_preparation_lower (z : V n d) (L : List (Matrix (V n d) (V n d) ℂ))
    (h : ∀ U ∈ L, SinglePair U)
    (he : L.foldl (fun v U => U *ᵥ v) (Ket z) = Uniform (V n d)) :
    n^d ≤ L.length + 1 := by
  have hi : occupied (Ket z) = {z} := by ext x;simp [occupied,Ket]
  have hu : occupied (Uniform (V n d)) = univ := by
    have ht := NeZero.ne n
    ext x
    simp [occupied,Uniform,ht]
  have hx := serial_growth L h (Ket z)
  rwa [he,hu,hi,card_singleton,card_univ,volume,add_comm] at hx

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
