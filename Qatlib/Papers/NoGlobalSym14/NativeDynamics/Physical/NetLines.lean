/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.NetDirections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting directions through one or two points

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Net

variable {A V : Type} {d : ℕ}

variable (L : Coordinates A V d) [DecidableEq A] [DecidableEq V]

/-- Indicator for sharing a fixed coordinate. -/
def equal (i : Fin d) (x y : V) : ℕ :=
  if L.label x i = L.label y i then 1 else 0

/-- Number of shared directions, including all d directions on the diagonal. -/
def count (x y : V) : ℕ := ∑ i, equal L i x y

/-- The unweighted edge indicator. -/
def edge (x y : V) : ℕ := if (graph L).Adj x y then 1 else 0

/-- Away from the diagonal the multiplicity is exactly the edge indicator. -/
theorem off {x y : V} (he : x ≠ y) : count L x y = edge L x y := by
  by_cases h : (graph L).Adj x y
  · obtain ⟨i,hi⟩ := h.2
    rw [count,edge,ite_eq_left h,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [equal,hi]
    · intro j _ hj
      exact ite_eq_right (fun ht => hj (unique L he ht hi))
  · have hn (i : Fin d) : L.label x i ≠ L.label y i := fun e => h ⟨he,i,e⟩
    simp [count,equal,edge,hn,h]

omit [DecidableEq V] in
/-- The multiplicity on the diagonal is d. -/
theorem diagonal (x : V) : count L x x = d := by simp [count,equal]

/-- Coordinate multiplicity as a diagonal correction to adjacency. -/
theorem split (x y : V) : count L x y = edge L x y + if x = y then d else 0 := by
  by_cases he : x = y
  · subst y
    simp [diagonal,edge]
  · simp [off L he,he]

variable [Fintype A] [Fintype V]

omit [DecidableEq V] in
/-- A line of any direction has exactly one point per label. -/
theorem line (hd : 2 ≤ d) (i : Fin d) (x : V) :
    ∑ z, equal L i x z = Fintype.card A := by
  have h := Fintype.card_congr (fiber L hd i (L.label x i))
  rw [Fintype.card_subtype,Finset.card_filter] at h
  simpa only [equal,eq_comm] using h

/-- Summing all incidences gives the degree d(s−1). -/
theorem regular (hd : 2 ≤ d) : (graph L).IsRegularOfDegree (d*(Fintype.card A-1)) := by
  intro x
  have he : (∑ z, count L x z) = d*Fintype.card A := by
    unfold count
    rw [Finset.sum_comm]
    simp [line L hd]
  simp_rw [split] at he
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)] at he
  have hn := Fintype.card_pos_iff.mpr (show Nonempty A from ⟨L.label x ⟨0,by omega⟩⟩)
  rw [← card_neighborSet_eq_degree]
  change Fintype.card {z // (graph L).Adj x z} = _
  rw [Fintype.card_subtype,Finset.card_filter,Nat.mul_sub,mul_one]
  unfold edge at he
  omega

end Net

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
