/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CircuitExport.Reversible

@[expose] public section

/-! Wire permutations and the one-hot encoding of a finite, possibly non-binary, space. -/

namespace Qatlib.Concepts.CircuitExport

open Qatlib.Foundations.PureStateMath
open scoped Classical

/-- The three-CNOT exchange swaps the two bits of each basis input. -/
theorem exchange_matrix {n : Nat} {slots : List Slot} (b : Bindings slots) (i j : Fin n)
    (ne : i ≠ j) :
    (exchange i j).matrix b = basisAction (fun x k => x (Equiv.swap i j k)) := by
  simp only [exchange, Circuit.ofList, Circuit.matrix, one_mul, cx_matrix b i j ne,
    cx_matrix b j i ne.symm, basisAction_comp]
  congr 1
  funext x k
  by_cases ki : k = i
  · subst k
    cases h1 : x i <;> cases h2 : x j <;>
      simp [Function.comp_apply, cxBits_apply, ne, h1, h2]
  · by_cases kj : k = j
    · subst k
      cases h1 : x i <;> cases h2 : x j <;>
        simp [Function.comp_apply, cxBits_apply, ne, ne.symm, h1, h2]
    · simp [Function.comp_apply, cxBits_apply, ki, kj, Equiv.swap_apply_of_ne_of_ne ki kj]

/-- The wire permutation for the generated prefix, written in output-to-input order. -/
def categoryPermutation (width : Nat) : (last : Nat) → last < width → Equiv.Perm (Fin width)
  | 0, _ => Equiv.refl _
  | k+1, h => (Equiv.swap (⟨0, by omega⟩ : Fin width) ⟨k+1,h⟩).trans
      (categoryPermutation width k (by omega))

/-- The implementation acts linearly by the prefix's wire permutation. -/
theorem rotatePrefix_matrix {n : Nat} {slots : List Slot} (b : Bindings slots)
    (k : Nat) (hk : k < n) :
    (rotatePrefix slots n k hk).matrix b = basisAction (fun x => x ∘ categoryPermutation n k hk) := by
  induction k with
  | zero =>
    ext r c
    simp [rotatePrefix, Circuit.matrix, basisAction, permMatrix, categoryPermutation, Matrix.one_apply]
  | succ k ih =>
    rw [rotatePrefix, Circuit.matrix, ih, exchange_matrix, basisAction_comp]
    · rfl
    · intro eq
      have := congrArg Fin.val eq
      change 0 = k + 1 at this
      omega

/-- One Boolean wire represents each category, with exactly one active wire. -/
def oneHot {n : Nat} (category : Fin n) : Reg n := fun j => decide (j = category)

/-- The output label is the inverse wire permutation of the input label for any dimension. -/
theorem rotate_oneHot (slots : List Slot) (n : Nat) (b : Bindings slots) (input : Fin (n+1)) :
    ApplyGate ((rotateCategories slots (n+1)).matrix b) (Ket (oneHot input)) =
      Ket (oneHot ((categoryPermutation (n+1) n (by omega)).symm input)) := by
  rw [rotateCategories, rotatePrefix_matrix]
  let wire := categoryPermutation (n+1) n (by omega)
  have action : oneHot input ∘ wire = oneHot (wire.symm input) := by
    funext j
    simp [oneHot, wire.eq_symm_apply]
  funext r
  simp [ApplyGate, Matrix.mulVec, dotProduct, basisAction, permMatrix, Ket, mul_ite, action, wire]

end Qatlib.Concepts.CircuitExport
