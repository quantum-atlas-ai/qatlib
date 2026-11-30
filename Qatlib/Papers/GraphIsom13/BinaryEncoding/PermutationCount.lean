/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GraphIsom13.BinaryEncoding
public import Qatlib.Papers.GraphIsom13.AutoEncoding
public import Mathlib.Data.Finite.Perm

@[expose] public section

/-!
# Counting valid permutation codes in the binary register

Equations (3)–(6) of [GaitanClark2014] use fixed-width binary blocks to
store vertex labels. A code is valid exactly when the decoded values are
distinct and lie in the vertex range. The encoder and decoder give an
equivalence with vertex permutations. This proves the exact finite
cardinalities without a Stirling approximation.

[Fixed preprint](https://arxiv.org/abs/1304.5773v2)
-/

set_option autoImplicit false

namespace Qatlib.Papers.GraphIsom13.BinaryEncoding

open Qatlib.Papers.GraphIsom13.BinaryEncoding
open Qatlib.Papers.GraphIsom13.AutoEncoding (permToStr)
open Qatlib.Papers.GraphIsom13.GiCost (encBits permOf)

/-- The decoded blocks are in range and do not repeat a vertex. -/
def IsPermutationCode {N : ℕ} (bits : Bits N) : Prop :=
  (∀ i, (parseEquiv N bits i).val < N) ∧ Function.Injective (parseEquiv N bits)

/-- Fixed-width encodings of vertex permutations are exactly the valid binary codes. -/
noncomputable def permutationCodeEquiv (N : ℕ) :
    Equiv.Perm (Fin N) ≃ {bits : Bits N // IsPermutationCode bits} where
  toFun π := ⟨(parseEquiv N).symm (permToStr π), by
    unfold IsPermutationCode
    rw [Equiv.apply_symm_apply]
    refine ⟨fun i => (π i).isLt, ?_⟩
    intro i j h
    have hv := congrArg (fun v => v.val) h
    exact π.injective (Fin.ext hv)⟩
  invFun bits := permOf (parseEquiv N bits.val) bits.property.1
    (fun _ _ h => bits.property.2 h)
  left_inv π := by
    ext i
    change (parseEquiv N ((parseEquiv N).symm (permToStr π)) i).val = (π i).val
    rw [Equiv.apply_symm_apply]
    rfl
  right_inv bits := by
    apply Subtype.ext
    apply (parseEquiv N).injective
    rw [Equiv.apply_symm_apply]
    funext i
    apply Fin.ext
    rfl

/-- The source's vertex-label encoding admits exactly `N!` valid binary strings. -/
theorem card_permutation_codes (N : ℕ) :
    Nat.card {bits : Bits N // IsPermutationCode bits} = N.factorial := by
  rw [← Nat.card_congr (permutationCodeEquiv N), Nat.card_perm, Nat.card_fin]

/-- The full fixed-width register has `2 ^ (N * encBits N)` binary strings. -/
theorem card_binary_register (N : ℕ) : Fintype.card (Bits N) = 2 ^ (N * encBits N) := by
  simp [Bits]

end Qatlib.Papers.GraphIsom13.BinaryEncoding
