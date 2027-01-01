/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Messages

@[expose] public section

/-!
# Exactness of one-site elimination

The contraction needed for a local imaginary-time observable in
arXiv:1901.07653v3, Section 2 of the supplementary information,
is an ordinary sum of products. Its dynamic program is exact on every
finite alphabet, including unequal alphabet sizes.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset
open Resource.DenseElimination

variable {N : ℕ} {D : Fin N → Type} [∀ i, Fintype (D i)]

/-- The uncontracted sum over all histories. It occurs only in the
specification of the smaller table algorithm. -/
def partition (g : Factors D) : ℂ := ∑ x : Assignment D, ∏ i, (g i x).value

private def left (N s : ℕ) := univ.filter (fun i : Fin N => i.val < s)

private def right (N s : ℕ) := univ.filter (fun i : Fin N => s ≤ i.val)

private theorem grow_left (i : Fin N) : left N (i.val+1) = insert i (left N i.val) := by
  ext j
  simp only [left, mem_filter, mem_insert, mem_univ, true_and, Fin.ext_iff]
  omega

private theorem shrink_right (i : Fin N) : right N i.val = insert i (right N (i.val+1)) := by
  ext j
  simp only [right, mem_filter, mem_insert, mem_univ, true_and, Fin.ext_iff]
  omega

private theorem replace_sum (f : Assignment D → ℂ) (i : Fin N) :
    ∑ x : Assignment D, ∑ a : D i, f (Function.update x i a) =
      (Fintype.card (D i) : ℂ) * ∑ x, f x := by
  let e : Assignment D × D i → Assignment D × D i := fun z =>
    (Function.update z.1 i z.2, z.1 i)
  have he : Function.Involutive e := by
    rintro ⟨x,a⟩
    simp [e]
  calc
    _ = ∑ z : Assignment D × D i, f (e z).1 := by rw [Fintype.sum_prod_type]
    _ = ∑ z : Assignment D × D i, f z.1 := Fintype.sum_equiv he.toPerm _ _ fun _ => rfl
    _ = _ := by simp [Fintype.sum_prod_type, mul_sum]

variable {K : Cuts N} {g : Factors D} (hg : Local K g) (z : Assignment D)

private def remainder (g : Factors D) (s : ℕ) (x : Assignment D) : ℂ :=
  ∏ j ∈ right N s, (g j x).value

include hg

omit [∀ i, Fintype (D i)] in
private theorem remainder_ignores (i : Fin N) (x : Assignment D) (a : D i) :
    remainder g (i.val+1) (Function.update x i a) = remainder g (i.val+1) x := by
  refine prod_congr rfl fun j hj => ?_
  have hij : i.val + 1 ≤ j.val := (mem_filter.mp hj).2
  apply hg j
  · exact Function.update_of_ne (by omega : j ≠ i) _ _
  intro k hk
  have := K.future _ k hk
  exact Function.update_of_ne (by omega : k ≠ i) _ _

private theorem intermediate (s : ℕ) (hs : s ≤ N) :
    ∑ x, message K g z s x * remainder g s x =
      (∏ i ∈ left N s, (Fintype.card (D i) : ℂ)) * partition g := by
  induction s with
  | zero => simp [message, messages, left, remainder, right, partition]
  | succ s ih =>
    let i : Fin N := ⟨s,hs⟩
    have hp := ih (Nat.le_of_succ_le hs)
    have he (x : Assignment D) : remainder g s x = (g i x).value * remainder g (s+1) x := by
      rw [remainder, shrink_right i, prod_insert, remainder]
      simp [right]
    have hr : left N (s+1) = insert i (left N s) := grow_left i
    rw [hr, prod_insert (by simp [left, i]), mul_assoc, ← hp, ← replace_sum _ i]
    refine sum_congr rfl fun x _ => ?_
    rw [message_succ hg z x i, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [he, remainder_ignores hg i x a, mul_assoc]

/-- The contracted value equals the full sum. Filling unused labels
can be done with any fixed assignment. -/
theorem contract_value : (contract K g z).value = partition g := by
  have he : K.live N = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have := K.future N i hi
    omega
  have hm (x : Assignment D) : message K g z N x = (contract K g z).value := by
    have hp : project (K.live N) x = project (K.live N) z := by
      funext i
      exact False.elim ((eq_empty_iff_forall_notMem.mp he) i i.property)
    rw [message, hp]
    rfl
  have h := intermediate hg z N le_rfl
  have hl : left N N = univ := by ext i; simp [left]
  have hr : right N N = ∅ := by ext i; simp [right]
  have hp : (∏ i, (Fintype.card (D i) : ℂ)) = Fintype.card (Assignment D) := by
    rw [Fintype.card_pi]
    push_cast
    rfl
  simp only [hm, remainder, hr, prod_empty, mul_one, sum_const, card_univ,
    nsmul_eq_mul, hl, hp] at h
  have : Nonempty (Assignment D) := ⟨z⟩
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_pos.ne' :
    (Fintype.card (Assignment D) : ℂ) ≠ 0) h

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
