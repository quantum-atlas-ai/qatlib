/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.UnitaryDigraph.MainResults.Quadrangular
public import Qatlib.Concepts.Circuit.Words.CircuitLang.WirePerm
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cyclic permutation patterns with diagonal entries

The displayed matrix in the proof of Proposition 1 of [Severini2003] has
a cyclic permutation off the diagonal. In sizes of at least three, any
nonzero diagonal entry creates a singleton outgoing intersection. A zero
diagonal gives a permutation matrix and satisfies quadrangularity.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs.Digraph
open Qatlib.Papers.UnitaryDigraph.MainResults.Quadrangular

namespace Qatlib.Papers.UnitaryDigraph.MainResults.RotatedDiagonal

/-- The pattern of a permutation matrix with independently selected diagonal entries. -/
def permutationWithLoops {V : Type} (σ : Equiv.Perm V) (loops : V → Prop) : Digraph V :=
  ⟨fun i j => i = σ j ∨ (i = j ∧ loops i)⟩

/-- The displayed off-diagonal cycle has a subdiagonal one in every nonfinal
column and a top-right one in the final column. -/
theorem displayed_adjacency {n : ℕ} (loops : Fin (n + 1) → Prop) (i j : Fin (n + 1)) :
    (permutationWithLoops (finRotate (n + 1)) loops).Adj i j ↔
      ((i : ℕ) = if j = Fin.last n then 0 else (j : ℕ) + 1) ∨ (i = j ∧ loops i) := by
  change (i = finRotate (n + 1) j ∨ _) ↔ _
  rw [← Fin.val_inj, coe_finRotate]

/-- If the permutation does not return in two steps, the chosen diagonal entry
leaves exactly one shared successor for the two indicated rows. -/
theorem common_out_neighbor_of_loop {V : Type} (σ : Equiv.Perm V) (loops : V → Prop)
    (v : V) (twice_ne : σ (σ v) ≠ v) (diagonal : loops v) :
    (permutationWithLoops σ loops).outNbrs (σ v) ∩
      (permutationWithLoops σ loops).outNbrs v = {v} := by
  have distinct : σ v ≠ v := fun h => twice_ne ((congrArg σ h).trans h)
  ext w
  simp only [Set.mem_inter_iff, mem_outNbrs, Set.mem_singleton_iff]
  change ((σ v = σ w ∨ (σ v = w ∧ loops (σ v))) ∧ (v = σ w ∨ (v = w ∧ loops v))) ↔ w = v
  constructor
  · rintro ⟨(h | ⟨rfl, _⟩), other⟩
    · exact (σ.injective h).symm
    · rcases other with h | ⟨h, _⟩
      · exact (twice_ne h.symm).elim
      · exact (distinct h.symm).elim
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inr ⟨rfl, diagonal⟩⟩

/-- With all diagonal flags false, the permutation matrix realizes the pattern. -/
theorem unitary_without_loops {V : Type} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (loops : V → Prop) (none : ∀ v, ¬ loops v) :
    IsUnitaryDigraph (permutationWithLoops σ loops) := by
  open Qatlib.Foundations.PureStateMath in
  refine ⟨permMatrix σ, Qatlib.Concepts.CircuitLang.WirePerm.permBijUni σ, ?_⟩
  intro i j
  change (if i = σ j then (1 : ℂ) else 0) ≠ 0 ↔
    i = σ j ∨ (i = j ∧ loops i)
  by_cases h : i = σ j <;> simp [h, none i]

/-- A cycle of length at least three has no return in two steps. -/
private theorem rotate_twice_ne {n : ℕ} (i : Fin (n + 3)) :
    finRotate (n + 3) (finRotate (n + 3) i) ≠ i := by
  intro h
  have values := congrArg Fin.val h
  change (finRotate (n + 3) (finRotate (n + 3) i)).val = i.val at values
  rw [coe_finRotate] at values
  by_cases last_successor : finRotate (n + 3) i = Fin.last (n + 2)
  · rw [ite_eq_left last_successor] at values
    have hi : i = 0 := Fin.ext values.symm
    subst i
    rw [finRotate_apply_zero] at last_successor
    have impossible := congrArg Fin.val last_successor
    simp at impossible
  · rw [ite_eq_right last_successor, coe_finRotate] at values
    by_cases last_i : i = Fin.last (n + 2)
    · rw [ite_eq_left last_i] at values
      have hi : i.val = n + 2 := congrArg Fin.val last_i
      omega
    · rw [ite_eq_right last_i] at values
      omega

/-- In the displayed pattern of size at least three, unitary support is
equivalent to a zero diagonal. -/
theorem displayed_unitary_iff {n : ℕ} (loops : Fin (n + 3) → Prop) :
    IsUnitaryDigraph (permutationWithLoops (finRotate (n + 3)) loops) ↔
      ∀ v, ¬ loops v := by
  constructor
  · intro unitary v hv
    have hout := outQuadrangular_of_isUnitaryDigraph _ unitary
    have hne : finRotate (n + 3) v ≠ v := fun h => rotate_twice_ne v ((congrArg (finRotate (n + 3)) h).trans h)
    have bound := hout (finRotate (n + 3) v) v hne
    rw [common_out_neighbor_of_loop _ _ v (rotate_twice_ne v) hv, Set.ncard_singleton] at bound
    exact bound rfl
  · exact unitary_without_loops _ loops

/-- The displayed graph is quadrangular exactly when every diagonal is zero. -/
theorem displayed_quadrangular_iff {n : ℕ} (loops : Fin (n + 3) → Prop) :
    Quadrangular (permutationWithLoops (finRotate (n + 3)) loops) ↔
      ∀ v, ¬ loops v := by
  constructor
  · intro quadrangular v hv
    have hne : finRotate (n + 3) v ≠ v := fun h => rotate_twice_ne v ((congrArg (finRotate (n + 3)) h).trans h)
    have obstruction := (quadrangular (finRotate (n + 3) v) v hne).1
    rw [common_out_neighbor_of_loop _ _ v (rotate_twice_ne v) hv, Set.ncard_singleton] at obstruction
    exact obstruction rfl
  · intro none i j hij
    have hu := unitary_without_loops (finRotate (n + 3)) loops none
    exact ⟨outQuadrangular_of_isUnitaryDigraph _ hu i j hij, by
      simpa only [reverse_outNbrs] using
        outQuadrangular_of_isUnitaryDigraph _ (isUnitaryDigraph_reverse _ hu) i j hij⟩

/-- With a zero diagonal, the arcs are indexed by their columns. -/
theorem arc_count_without_loops {n : ℕ} (loops : Fin (n + 3) → Prop)
    (none : ∀ v, ¬ loops v) :
    Nat.card {p : Fin (n + 3) × Fin (n + 3) //
      (permutationWithLoops (finRotate (n + 3)) loops).Adj p.1 p.2} = n + 3 := by
  let σ := finRotate (n + 3)
  let e : {p : Fin (n + 3) × Fin (n + 3) //
      (permutationWithLoops σ loops).Adj p.1 p.2} ≃ Fin (n + 3) :=
    { toFun := fun p => p.val.2
      invFun := fun j => ⟨(σ j, j), Or.inl rfl⟩
      left_inv := fun p => by
        apply Subtype.ext
        change (σ p.val.2, p.val.2) = p.val
        have first : p.val.1 = σ p.val.2 := by
          rcases p.property with rotated | ⟨_, diagonal⟩
          · exact rotated
          · exact (none p.val.1 diagonal).elim
        exact Prod.ext first.symm rfl
      right_inv := fun _ => rfl }
  simpa using Nat.card_congr e

/-- With the source's count of twice the size minus two, the displayed
pattern in size at least three does fail quadrangularity. -/
theorem not_quadrangular_of_arc_count {n : ℕ} (loops : Fin (n + 3) → Prop)
    (count : Nat.card {p : Fin (n + 3) × Fin (n + 3) //
      (permutationWithLoops (finRotate (n + 3)) loops).Adj p.1 p.2} = 2 * ((n + 3) - 1)) :
    ¬ Quadrangular (permutationWithLoops (finRotate (n + 3)) loops) := by
  intro h
  have cycle_count := arc_count_without_loops loops ((displayed_quadrangular_iff loops).mp h)
  rw [count] at cycle_count
  omega

end Qatlib.Papers.UnitaryDigraph.MainResults.RotatedDiagonal
