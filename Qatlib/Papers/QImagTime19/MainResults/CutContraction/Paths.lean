/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Messages

@[expose] public section

/-!
# Ordered matrix products as sums over histories

For each prefix in Eq. (23) of arXiv:1901.07653v3, we first sum over
all computational paths with a prescribed last basis state. This
algebraic expansion keeps the original order of the matrix factors.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset Matrix

variable {A : Type} [Fintype A] {L : ℕ}

/-- A sequence of basis labels at times 0 through L. -/
abbrev Path (A : Type) (L : ℕ) := Fin (L+1) → A

/-- The amplitude of an unnormalized path from the input column. -/
def weight (U : ℕ → Matrix A A ℂ) (u : A → ℂ) (p : Path A L) : ℂ :=
  u (p 0) * ∏ j : Fin L, U j.val (p j.succ) (p j.castSucc)

/-- Unnormalized amplitude at a fixed endpoint. -/
def endpoint [DecidableEq A] (U : ℕ → Matrix A A ℂ) (u : A → ℂ) (L : ℕ) (a : A) : ℂ :=
  ∑ p : Path A L, if p (Fin.last L) = a then weight U u p else 0

omit [Fintype A] in
/-- Appending one label multiplies the weight by the last transition. -/
theorem weight_snoc (U : ℕ → Matrix A A ℂ) (u : A → ℂ) (p : Path A L) (b : A) :
    weight U u (L := L+1) (Fin.snoc p b) = weight U u p * U L b (p (Fin.last L)) := by
  rw [weight, Fin.prod_univ_castSucc, weight, mul_assoc]
  have hi (i : Fin L) : i.castSucc.succ = i.succ.castSucc := rfl
  have hl : (Fin.last L).succ = Fin.last (L+1) := rfl
  have hz : (0 : Fin (L+2)) = (0 : Fin (L+1)).castSucc := rfl
  simp only [hz, hi, hl, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

variable [DecidableEq A]

/-- With no transitions the path sum is the initial column. -/
theorem endpoint_zero (U : ℕ → Matrix A A ℂ) (u : A → ℂ) (a : A) :
    endpoint U u 0 a = u a := by
  unfold endpoint
  rw [sum_eq_single (fun _ => a)]
  · simp [weight]
  · intro p _ hp
    have he : p 0 ≠ a := fun he => hp (funext fun i => by
      rw [show i = 0 by omega]; exact he)
    simp [he]
  simp

/-- The endpoint path sum satisfies precisely one ordered matrix-vector
update, with no assumption of pairwise commutation. -/
theorem endpoint_succ (U : ℕ → Matrix A A ℂ) (u : A → ℂ) (L : ℕ) (b : A) :
    endpoint U u (L+1) b = ∑ a, U L b a * endpoint U u L a := by
  let e := Fin.snocEquiv (fun _ : Fin (L+2) => A)
  unfold endpoint
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have he (z : A × Path A L) : e z = Fin.snoc z.2 z.1 := rfl
  simp only [he, Fin.snoc_last, weight_snoc, mul_sum, mul_ite, mul_zero]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun a (p : Path A L) =>
    if p (Fin.last L) = a then U L b a * weight U u p else 0)]
  refine sum_congr rfl fun p _ => ?_
  simp [mul_comm]

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
