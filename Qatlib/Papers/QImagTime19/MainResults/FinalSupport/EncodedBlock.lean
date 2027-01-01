/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SpreadState

@[expose] public section

/-!
# The encoded output is a single block times individual qubits

Only the exceptional set and the physical locations of the label bits
are needed in the joint block. Every coordinate elsewhere has exactly
its preferred amplitude factor even after the coherent summation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

namespace Encoding

variable {N t : ℕ} (E : Finset (Fin N)) (a : Fin N → State Bool)
  (f : Option ↥E × Fin t ↪ Rest E)

/-- The exceptional set and all sites reserved for the label encoding. -/
def block := E ∪ Finset.univ.image fun j => (f j).val

theorem block_size : (block E f).card ≤ E.card + t * (E.card + 1) := by
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add_left
  refine Finset.card_image_le.trans ?_
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_option,Fintype.card_coe,Fintype.card_fin]
  exact le_of_eq (mul_comm _ _)

private def outsideEquiv {B : Finset (Fin N)} (hs : E ⊆ B) :
    {j : Rest E // j.val ∉ B} ≃ {j : Fin N // j ∉ B} where
  toFun j := ⟨j.val.val,j.property⟩
  invFun j := ⟨⟨j.val,fun h => j.property (hs h)⟩,j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem split_word {B : Finset (Fin N)} (hs : E ⊆ B)
    (j : Rest E → Bool) (hj : ∀ i : Rest E, i.val ∉ B → j i = false) (x : Bits N) :
    word (fun i : Rest E => a i) j (fun k => x k) =
      (∏ i : {i : Rest E // i.val ∈ B},
        frame (a i.val) (x i.val) (j i.val)) *
      ∏ i ∈ Bᶜ, amp (a i) (x i) := by
  rw [word,← Fintype.prod_subtype_mul_prod_subtype (fun i : Rest E => i.val ∈ B),
    Finset.prod_subtype (p := fun i => i ∉ B) Bᶜ (fun i => Finset.mem_compl)]
  congr 1
  refine Fintype.prod_equiv (outsideEquiv E hs) _ _ fun i => ?_
  rw [hj i.val i.property]
  rfl

/-- A single physical block suffices to provide the whole nonproduct
part of the encoded state. The unused physical qubits factor exactly. -/
theorem factorization (X : Matrix (E → Bool) (E → Bool) ℂ) :
    let B := block E f
    ∃ b : (B → Bool) → ℂ, ∀ x : Bits N,
      amp (encode E a f X) x = b (fun j : B => x j) * ∏ i ∈ Bᶜ, amp (a i) (x i) := by
  intro B
  have hs : E ⊆ B := Finset.subset_union_left
  have hm (j : Option ↥E × Fin t) : (f j).val ∈ B :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  let b (x : B → Bool) := ∑ j, (X * spread t (E → Bool)) (fun i => x ⟨i.val,hs i.property⟩) j *
    ∏ i : {i : Rest E // i.val ∈ B},
      frame (a i.val) (x ⟨i.val.val,i.property⟩) (layout f j i.val)
  refine ⟨b,?_⟩
  intro x
  rw [encode_entry]
  unfold b
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hj (i : Rest E) (hi : i.val ∉ B) : layout f j i = false := by
    apply off_layout
    rintro ⟨k,hk⟩
    exact hi (hk ▸ hm k)
  rw [split_word E a hs (layout f j) hj x,mul_assoc]

end Encoding

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
