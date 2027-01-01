/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Edges
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Exact optimum on even and odd cycles

An alternating assignment changes across every ordinary edge.
It also changes across the closing edge precisely for even length.
An odd ring admits no two-coloring, so at least one change is lost.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open SimpleGraph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {n : ℕ}

/-- No assignment or two-slot edge coloring changes at all cyclic
successors when the number of vertices is odd. -/
theorem odd_obstruction (h : Odd (n+3)) (x : Fin (n+3) → Bool) :
    ∃ i, x i = x (i+1) := by
  by_contra! hx
  have hc : (cycleGraph (n+3)).Coloring Bool := Coloring.mk x (by
    intro i j he
    rcases adj_iff.mp he with rfl|rfl
    · exact (hx j).symm
    · exact hx i)
  have hl := hc.colorable.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd _ (by omega) h,Fintype.card_bool] at hl
  norm_num at hl

/-- Cardinal formulation of the physical cut readout. -/
theorem cut_card (x : Fin (n+3) → Bool) :
    cut (cycleGraph (n+3)).edgeFinset x =
      ((Finset.univ.filter fun i => x i ≠ x (i+1)).card:ℝ) := by
  rw [cut_eq,Finset.card_filter,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : x i = x (i+1) <;> simp [h]

/-- The parity string used both for cutting and for scheduling. -/
def alternating (i : Fin (n+3)) : Bool := decide (i.val % 2 = 0)

/-- Exactly the closing edge can fail to change. -/
theorem alternating_changes (i : Fin (n+3)) :
    alternating i ≠ alternating (i+1) ↔ Even (n+3) ∨ i ≠ Fin.last (n+2) := by
  simp only [alternating,ne_eq,decide_eq_decide,Fin.val_add_one,Nat.even_iff]
  split
  · next he =>
      subst i
      rw [Fin.val_last]
      omega
  · omega

/-- Every assignment is bounded by the number of edges. -/
theorem cut_le (x : Fin (n+3) → Bool) :
    cut (cycleGraph (n+3)).edgeFinset x ≤ ((n+3:ℕ):ℝ) := by
  rw [cut_card,Nat.cast_le]
  simpa only [Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter fun i => x i ≠ x (i+1))

/-- The full cut is realized in every even cycle. -/
theorem even_optimum (h : Even (n+3)) :
    IsGreatest (Set.range (cut (cycleGraph (n+3)).edgeFinset)) ((n+3:ℕ):ℝ) := by
  refine ⟨⟨alternating,?_⟩,?_⟩
  · rw [cut_card]
    simp [alternating_changes,h]
  rintro _ ⟨x,rfl⟩
  exact cut_le x

/-- In every odd cycle the optimum is the number of edges minus one. -/
theorem odd_optimum (h : Odd (n+3)) :
    IsGreatest (Set.range (cut (cycleGraph (n+3)).edgeFinset)) ((n+2:ℕ):ℝ) := by
  have he : (Finset.univ.erase (Fin.last (n+2))).card = n+2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  refine ⟨⟨alternating,?_⟩,?_⟩
  · rw [cut_card]
    have hs : (Finset.univ.filter fun i : Fin (n+3) => alternating i ≠ alternating (i+1)) =
        Finset.univ.erase (Fin.last (n+2)) := by
      ext i
      simp [alternating_changes,Nat.not_even_iff_odd.mpr h]
    rw [hs,he]
  rintro _ ⟨x,rfl⟩
  obtain ⟨i,hi⟩ := odd_obstruction h x
  rw [cut_card,Nat.cast_le]
  have hs : (Finset.univ.filter fun j => x j ≠ x (j+1)) ⊆ Finset.univ.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun he => (Finset.mem_filter.mp hj).2 (he.symm ▸ hi),Finset.mem_univ _⟩
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  omega

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
