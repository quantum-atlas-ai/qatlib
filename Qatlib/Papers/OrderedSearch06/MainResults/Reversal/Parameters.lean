/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Reversal.Reduction
public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independent real coordinates and exact even and odd parameter counts
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Reversal

open Finset Matrix
open scoped ComplexOrder
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedSearch06.LaurentDefs

variable {n : ℕ}

/-- The independent entries of a real symmetric matrix are indexed by
unordered pairs with repetition. The inverse reconstructs all entries. -/
def entries (n : ℕ) : SymmetricBlock n ≃ (Sym2 (Fin n) → ℝ) where
  toFun A := Sym2.lift ⟨fun i j => (A.val i j).re,fun i j =>
    congrArg Complex.re (congrFun (congrFun A.property.1 j) i)⟩
  invFun v := ⟨Matrix.of (fun i j => ((Sym2.lift.symm v).val i j : ℂ)),
    by
      constructor
      · ext i j
        exact congrArg Complex.ofReal ((Sym2.lift.symm v).property j i)
      · intro i j
        simp⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (A.property.2 i j))
  right_inv v := by
    funext z
    induction z using Sym2.ind with
    | _ i j => simp

/-- Choose a block and an unordered pair of coordinates within it. -/
abbrev Slot (n : ℕ) := Sym2 (Fin ((n+1)/2)) ⊕ Sym2 (Fin (n/2))

/-- The parameters are a genuine coordinate system on all intermediate
variables after averaging, before imposing the SDP constraints. -/
def parameters (n k : ℕ) :
    (Fin (k-1) → Reduced n) ≃ (Fin (k-1) × Slot n → ℝ) :=
  let each := ((coordinates n).trans ((entries _).prodCongr (entries _))).trans
    (Equiv.sumArrowEquivProdArrow _ _ ℝ).symm
  (Equiv.arrowCongr (Equiv.refl _) each).trans (Equiv.curry _ _ _).symm

/-- An independent real entry for each unordered pair, including the diagonal. -/
theorem triangular (m : ℕ) : 2 * Fintype.card (Sym2 (Fin m)) = m*(m+1) := by
  rw [Sym2.card,Fintype.card_fin,Nat.choose_two_right,Nat.add_sub_cancel,
    Nat.mul_comm (m+1),Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one m)]

/-- Two equal blocks at even size. The count includes only intermediate
stages, since the two endpoints are prescribed. -/
theorem even_count (m k : ℕ) :
    Fintype.card (Fin (k-1) × Slot (2*m)) = m*(m+1)*(k-1) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,
    show (2*m+1)/2 = m by omega,show 2*m/2=m by omega,
    ← two_mul,triangular,Nat.mul_comm]

/-- The extra central column contributes to the positive block at odd size. -/
theorem odd_count (m k : ℕ) :
    Fintype.card (Fin (k-1) × Slot (2*m+1)) = (m+1)^2*(k-1) := by
  have he : Fintype.card (Sym2 (Fin (m+1))) + Fintype.card (Sym2 (Fin m)) = (m+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [mul_add,triangular,triangular]
    ring
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,
    show (2*m+1+1)/2 = m+1 by omega,show (2*m+1)/2=m by omega,he,Nat.mul_comm]

end Qatlib.Papers.OrderedSearch06.MainResults.Reversal
