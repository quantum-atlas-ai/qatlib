/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.WireSeparation

@[expose] public section

/-!
# Interaction components of a measurement record

Condition on a complete history of choices and outcomes in the
uncomputation of Section 3.1 of arXiv:2504.01065v1. Each branch is a
sequence of two-wire maps and arbitrary local maps. The latter include
the local projections and resets. Each paid map can connect at most two
previous components. Records may have unrelated choices of pairs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.RecordPartition

open WireSeparation FlagObstruction

/-- One two-wire linear operation, with arbitrary local maps on the remaining wires. -/
structure Interaction (W : Type) where
  /-- First slot. -/
  first : W
  /-- Second slot. -/
  second : W
  /-- Operator of the selected outcome, possibly nonunitary. -/
  pair : Matrix Pair Pair ℂ
  /-- The spectator operations at this point in the history. -/
  rest : W → Matrix Bool Bool ℂ

variable {W : Type} [DecidableEq W]

/-- A cut respects a partition if each component is entirely on one side. -/
def Respects (p : W → W) (S : Finset W) :=
  ∀ i j, p i = p j → (i ∈ S ↔ j ∈ S)

variable [Fintype W]

/-- Branch action, including the final one-wire operations. -/
def run (A : W → Matrix Bool Bool ℂ) : List (Interaction W) → Map W
  | [] => factors Finset.univ A
  | g :: gs => run A gs * contact g.first g.second g.pair g.rest

/-- A partition is encoded by its nonempty fibers. -/
def colors (p : W → W) : Finset W := Finset.univ.image p

/-- Physical wires in one component. -/
def block (p : W → W) (u : W) := Finset.univ.filter fun i => p i = u

private def merge (p : W → W) (i j : W) : W → W :=
  fun u => if p u = p i then p j else p u

private theorem decrease (p : W → W) (i j : W) :
    (colors p).card ≤ (colors (merge p i j)).card + 1 := by
  apply le_trans _ (Finset.card_insert_le (p i) _)
  apply Finset.card_le_card
  intro u hu
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
  by_cases h : p v = p i
  · exact Finset.mem_insert.mpr (Or.inl h)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨v,hv,by simp [merge,h]⟩))

/-- Find interaction components across whose unions the entire branch
has the entry-product separation property. Isolated wires contribute zero. -/
theorem partition (A : W → Matrix Bool Bool ℂ) (gs : List (Interaction W)) :
    ∃ p : W → W, Fintype.card W ≤ gs.length + (colors p).card ∧
      ∀ S, Respects p S → Separate S (run A gs) := by
  induction gs with
  | nil =>
    exact ⟨id,by simp [colors], fun S _ => factors_separate _ S A⟩
  | cons g gs ih =>
    obtain ⟨p,hp,hm⟩ := ih
    refine ⟨merge p g.first g.second,?_,?_⟩
    · have := decrease p g.first g.second
      rw [List.length_cons]
      omega
    intro S hs
    have ho : Respects p S := fun i j he => hs i j (by simp only [merge,he])
    have he := hs g.first g.second (by simp [merge])
    exact WireSeparation.mul (hm S ho) (contact_separate he _ _)

/-- Sum of component sizes minus one per nonempty component is bounded
by the number of interactions used in this record. -/
theorem capacity {p : W → W} {k : ℕ} (hp : Fintype.card W ≤ k + (colors p).card) :
    ∑ u ∈ colors p, ((block p u).card - 1) ≤ k := by
  have he (u : W) (hu : u ∈ colors p) : (block p u).card - 1 + 1 = (block p u).card := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,rfl⟩⟩)
  have hh := Finset.sum_congr (Finset.Subset.antisymm
    (Finset.Subset.refl (colors p)) (Finset.Subset.refl _)) he
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at hh
  have ht : Fintype.card W = ∑ u ∈ colors p, (block p u).card := by
    simpa only [Finset.card_univ,colors,block] using Finset.card_eq_sum_card_image p Finset.univ
  omega

end Qatlib.Papers.RiemannQITE25.MainResults.RecordPartition
