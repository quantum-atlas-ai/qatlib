/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Slots

@[expose] public section

/-!
# Disjoint orientations by the first differing address bit
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalSlots

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists (Slots Sparse)
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)

variable {D d n m q b : ℕ} {A : Operator D} {M : ℝ}

/-- Diagonal entries get one class. For an off-diagonal position,
record a differing bit and the row address on that bit. -/
abbrev Shade (n : ℕ) := Option (Fin n × Bool)

theorem shade_card (n : ℕ) : Fintype.card (Shade n) = n*2+1 := by
  simp [Shade]

/-- The least differing bit is observable by local comparisons. -/
def Matches (c : Shade n) (x y : Reg n) : Prop :=
  match c with
  | none => x = y
  | some (i,v) => x i = v ∧ y i ≠ v ∧ ∀ j, j < i → x j = y j

theorem assign (x y : Reg n) : ∃ c, Matches c x y := by
  by_cases h : x=y
  · exact ⟨none,h⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let S := Finset.univ.filter (fun j => x j ≠ y j)
  have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let a := S.min' hs
  have ha : x a ≠ y a := (Finset.mem_filter.mp (S.min'_mem hs)).2
  refine ⟨some (a,x a),rfl,Ne.symm ha,fun j hj => ?_⟩
  by_contra hn
  exact (not_le_of_gt hj) (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))

theorem unique {x y : Reg n} {c f : Shade n} (h : Matches c x y) (k : Matches f x y) :
    c = f := by
  rcases c with _|⟨i,v⟩ <;> rcases f with _|⟨j,w⟩
  · rfl
  · exact (k.2.1 ((congrFun (show x=y from h) j).symm.trans k.1)).elim
  · exact (h.2.1 ((congrFun (show x=y from k) i).symm.trans h.1)).elim
  · rcases lt_trichotomy i j with h₁|h₁|h₁
    · exact (h.2.1 ((k.2.2 _ h₁).symm.trans h.1)).elim
    · subst j
      rw [h.1.symm.trans k.1]
    · exact (k.2.1 ((h.2.2 _ h₁).symm.trans k.1)).elim

/-- Two consecutive directed edges in one class can only be loops. -/
theorem disjoint {x y z : Reg n} {c : Shade n} (h : Matches c x y) (k : Matches c y z) :
    x = y ∧ y = z := by
  rcases c with _|⟨i,v⟩
  · exact ⟨h,k⟩
  · exact (h.2.1 k.1).elim

end Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
