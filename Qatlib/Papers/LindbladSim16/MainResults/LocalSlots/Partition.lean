/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalSlots.Exchange

@[expose] public section

/-!
# Partition of the sparse input using only slots and oriented colors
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

open scoped Classical

/-- A choice of two sparse slots and one oriented address class. -/
abbrev Class (d n : ℕ) := (Fin d × Fin d) × Shade n

theorem class_card (d n : ℕ) : Fintype.card (Class d n) = d*d*(n*2+1) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,shade_card]

variable (R : Slots d A) (e : Fin D ≃ Reg n)

theorem membership (k : Class d n) (i j : Fin D) :
    Edge (ports R k.1) e k.2 i j ↔
      (∃ h : A i j ≠ 0, (R.row i ⟨j,h⟩,R.col j ⟨i,h⟩) = k.1) ∧ Matches k.2 (e i) (e j) := by
  rw [←reciprocal,and_assoc]
  rfl

theorem edge_iff {U : Ports D} {c : Shade n} {i j : Fin D} :
    Edge U e c i j ↔ Front U e c i ∧ permutation U e c i = j := by
  constructor
  · exact fun h => ⟨h.front,h.forward⟩
  · rintro ⟨h,rfl⟩
    change Edge U e c i (exchange U e c i)
    rw [Edge.forward h]
    exact h

/-- The occupied entries of one class, allowing a new value on the
same support, for instance one quantized bit of a complex matrix. -/
def part (k : Class d n) (B : Operator D) : Operator D :=
  Matrix.of fun i j => if Edge (ports R k.1) e k.2 i j then B i j else 0

theorem partition (B : Operator D) (hz : ∀ i j, A i j = 0 → B i j = 0) :
    ∑ k, part R e k B = B := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases h : A i j = 0
  · simp [part,hz i j h]
  obtain ⟨c,hc⟩ := assign (e i) (e j)
  let k : Class d n := ((R.row i ⟨j,h⟩,R.col j ⟨i,h⟩),c)
  have hk : Edge (ports R k.1) e k.2 i j := (membership R e k i j).mpr ⟨⟨h,rfl⟩,hc⟩
  rw [Finset.sum_eq_single k]
  · exact ite_eq_left hk
  · intro l _ hl
    have hn : ¬ Edge (ports R l.1) e l.2 i j := by
      intro hv
      obtain ⟨⟨_,hp⟩,hs⟩ := (membership R e l i j).mp hv
      exact hl (Prod.ext hp.symm (unique hs hc))
    exact ite_eq_right hn
  · simp

end Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
