/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QWalkConnect98.MainResults.WalkOperator.WalkOperatorAction

/-!
# Conjugated exchange symmetry of the pair-space walk

The reflection on closed neighbourhoods conjugates the coordinate exchange.
Together with the diagonal compression this supplies finite walk identities for
[Watrous1998], Sections 3–4. The log-space reduction closure from the end of the
preprint is a separate hypothesis of the public conditional Theorem 1.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Qatlib.Papers.QWalkConnect98.MainResults

open Qatlib.Papers.QWalkConnect98.MainResults.WalkOperator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reflecting twice restores every amplitude if the closed neighbourhoods have size `d + 1`. -/
theorem closed_neighbourhood_reflection_involutive
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hcard : ∀ u, (closedNbhd G u).card = d + 1) :
    Function.Involutive (fun x : V × V → ℝ => walkF G d *ᵥ x) := by
  intro x
  funext ⟨u, v⟩
  change (walkF G d *ᵥ (walkF G d *ᵥ x)) (u, v) = x (u, v)
  have hsum : (∑ w ∈ closedNbhd G u, (walkF G d *ᵥ x) (u, w)) =
      -(∑ w ∈ closedNbhd G u, x (u, w)) := by
    calc
      _ = ∑ w ∈ closedNbhd G u, (x (u, w) -
          2 / ((d : ℝ) + 1) * ∑ z ∈ closedNbhd G u, x (u, z)) := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [walkF_mulVec_apply, ite_eq_left hw]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_add,
          Nat.cast_one]
        have hd : (d : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
  by_cases hm : v ∈ closedNbhd G u
  · rw [walkF_mulVec_apply, ite_eq_left hm, hsum, walkF_mulVec_apply, ite_eq_left hm]
    ring
  · rw [walkF_mulVec_apply, ite_eq_right hm, walkF_mulVec_apply, ite_eq_right hm]

/-- The walk fixes exactly the reflection images of vectors symmetric under coordinate exchange. -/
theorem pair_walk_fixed_iff_symmetric_reflection
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hcard : ∀ u, (closedNbhd G u).card = d + 1) (x : V × V → ℝ) :
    walkF G d *ᵥ (walkX *ᵥ (walkF G d *ᵥ x)) = x ↔
      ∀ a b, (walkF G d *ᵥ x) (a, b) = (walkF G d *ᵥ x) (b, a) := by
  have hinv := closed_neighbourhood_reflection_involutive G d hcard
  constructor
  · intro h a b
    have he := congrArg (fun y => walkF G d *ᵥ y) h
    change walkF G d *ᵥ (walkF G d *ᵥ (walkX *ᵥ (walkF G d *ᵥ x))) =
      walkF G d *ᵥ x at he
    rw [show walkF G d *ᵥ (walkF G d *ᵥ (walkX *ᵥ (walkF G d *ᵥ x))) =
      walkX *ᵥ (walkF G d *ᵥ x) from hinv _] at he
    have h' := congrFun he (b, a)
    rwa [walkX_mulVec_apply] at h'
  · intro h
    have he : walkX *ᵥ (walkF G d *ᵥ x) = walkF G d *ᵥ x := by
      funext ⟨a, b⟩
      rw [walkX_mulVec_apply, h]
    rw [he]
    exact hinv x

/-- The uncompressed pair walk is an involution, by the two involutive factors. -/
theorem uncompressed_pair_walk_involutive
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hcard : ∀ u, (closedNbhd G u).card = d + 1) :
    Function.Involutive (fun x : V × V → ℝ => walkF G d *ᵥ (walkX *ᵥ (walkF G d *ᵥ x))) := by
  have hf := closed_neighbourhood_reflection_involutive G d hcard
  have hx : Function.Involutive (fun x : V × V → ℝ => walkX *ᵥ x) := by
    intro x
    funext p
    change (walkX *ᵥ (walkX *ᵥ x)) p = x p
    rw [walkX_mulVec_apply, walkX_mulVec_apply]
  intro x
  change walkF G d *ᵥ (walkX *ᵥ (walkF G d *ᵥ
    (walkF G d *ᵥ (walkX *ᵥ (walkF G d *ᵥ x))))) = x
  rw [show walkF G d *ᵥ (walkF G d *ᵥ (walkX *ᵥ (walkF G d *ᵥ x))) =
    walkX *ᵥ (walkF G d *ᵥ x) from hf _, show walkX *ᵥ (walkX *ᵥ (walkF G d *ᵥ x)) =
    walkF G d *ᵥ x from hx _]
  exact hf x

/-- Two disjoint triangles, with the component encoded by the quotient by three. -/
def trianglePairGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ u.val / 3 = v.val / 3
  symm := ⟨fun {_ _} h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel trianglePairGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ u.val / 3 = v.val / 3))

/-- The compressed degree-two walk mixes only within the source triangle in three steps. -/
theorem triangle_pair_three_steps :
    (walkM trianglePairGraph 2 ^ 3) *ᵥ basisVec (0 : Fin 6) =
      ![25 / 81, 28 / 81, 28 / 81, 0, 0, 0] := by
  have h₁ : walkM trianglePairGraph 2 *ᵥ basisVec (0 : Fin 6) =
      ![1 / 9, 4 / 9, 4 / 9, 0, 0, 0] := by
    funext v
    fin_cases v <;> norm_num [walkM, walkA, walkB, adjMatrix, trianglePairGraph, basisVec,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]
  have h₂ : walkM trianglePairGraph 2 *ᵥ ![1 / 9, 4 / 9, 4 / 9, 0, 0, 0] =
      ![33 / 81, 24 / 81, 24 / 81, 0, 0, 0] := by
    funext v
    fin_cases v <;> norm_num [walkM, walkA, walkB, adjMatrix, trianglePairGraph,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]
  rw [pow_succ', pow_succ', pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h₁, h₂]
  funext v
  fin_cases v <;> norm_num [walkM, walkA, walkB, adjMatrix, trianglePairGraph,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

end Qatlib.Papers.QWalkConnect98.MainResults
