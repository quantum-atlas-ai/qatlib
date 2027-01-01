/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Events
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exchanging unexposed positions under the uniform permutation law

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {V : Type} [Fintype V] [DecidableEq V] {M T : Finset V} {x y : V}


/-- The prescribed positions of T are all in the scrambled set. -/
def occupied (M T : Finset V) (π : Equiv.Perm V) := ∀ x ∈ T, π.symm x ∈ M

omit [Fintype V] [DecidableEq V] in
/-- Agreement with containment in the actual image of M. -/
theorem occupied_image (π : Equiv.Perm V) :
    occupied M T π ↔ T ⊆ M.map π.toEmbedding := by
  constructor
  · intro h i hi
    exact Finset.mem_map.mpr ⟨_,h i hi,π.apply_symm_apply _⟩
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp (h hi)
    change π.symm (π j) ∈ M
    rwa [π.symm_apply_apply]

omit [Fintype V] in
/-- Inserting one more site adds one preimage test. -/
theorem occupied_insert (π : Equiv.Perm V) :
    occupied M (insert x T) π ↔ π.symm x ∈ M ∧ occupied M T π := by
  simp [occupied]

omit [Fintype V] in
/-- Transposing two output labels never changes the tested part when both are fresh. -/
theorem fixed_sites (π : Equiv.Perm V) (hx : x ∉ T) (hy : y ∉ T) :
    occupied M T (π.trans (Equiv.swap x y)) ↔ occupied M T π := by
  unfold occupied
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have e := Equiv.swap_apply_of_ne_of_ne (a := x) (b := y) (x := i)
    (fun h => hx (h ▸ hi)) (fun h => hy (h ▸ hi))
  simp only [Equiv.symm_trans_apply,Equiv.symm_swap,e]

/-- A bijection of the entire outcome space. -/
def transpose_output (x y : V) : Equiv.Perm (Equiv.Perm V) where
  toFun π := π.trans (Equiv.swap x y)
  invFun π := π.trans (Equiv.swap x y)
  left_inv π := by ext; simp
  right_inv π := by ext; simp

/-- Every unexposed position has the same insertion count. -/
theorem fresh_count (M : Finset V) (hx : x ∉ T) (hy : y ∉ T) :
    tally (occupied M (insert x T)) = tally (occupied M (insert y T)) := by
  unfold tally
  rw [← Equiv.sum_comp (transpose_output x y) (fun π => flag (occupied M (insert x T) π))]
  apply Finset.sum_congr rfl
  intro π _
  change flag (occupied M (insert x T) (π.trans (Equiv.swap x y))) = _
  rw [propext (occupied_insert _),propext (occupied_insert π)]
  simp only [fixed_sites π hx hy,Equiv.symm_trans_apply,Equiv.symm_swap,Equiv.swap_apply_left]

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
