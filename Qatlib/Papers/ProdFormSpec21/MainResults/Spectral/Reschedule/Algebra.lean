/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RealSchedule
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Generator sums and signed commutator sums under concatenation

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

variable {D N k d w m n L : ℕ} {τ υ : Type*}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {xs ys zs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs hs : List (List τ)}
variable {ps : List (τ × τ)} {bs : List (List (τ × τ))}
variable {t ε gap δ J C : ℝ}

/-- A cut between any two lists contributes the commutator of the two sums. -/
theorem leading_append (xs ys : List (Matrix (Fin D) (Fin D) ℂ)) :
    leading (xs ++ ys) = leading xs + leading ys + pfComm xs.sum ys.sum := by
  induction xs with
  | nil => simp [leading, pfComm]
  | cons F xs ih =>
    rw [List.cons_append, leading, leading, List.sum_append, List.sum_cons, ih]
    unfold pfComm
    noncomm_ring

/-- Reversing the order negates the entire quadratic error coefficient. -/
theorem leading_reverse (xs : List (Matrix (Fin D) (Fin D) ℂ)) :
    leading xs.reverse = -leading xs := by
  induction xs with
  | nil => simp [leading]
  | cons F xs ih =>
    rw [List.reverse_cons, leading_append, ih, List.sum_reverse]
    simp only [leading, List.sum_cons, List.sum_nil, pfComm]
    noncomm_ring

/-- The two opposite passes of a symmetric product have zero signed sum. -/
theorem symmetric_leading (xs : List (Matrix (Fin D) (Fin D) ℂ)) :
    leading (xs ++ xs.reverse) = 0 := by
  simp [leading_append, leading_reverse, pfComm]

/-- A four-pulse block with zero total generator retains a chosen commutator. -/
theorem loop_leading (F G : Matrix (Fin D) (Fin D) ℂ) :
    leading [F, G, -F, -G] = pfComm (F + F) G := by
  simp only [leading, List.sum_cons, List.sum_nil, pfComm]
  noncomm_ring

/-- A zero-sum list contributes no cross term with its neighbors. -/
theorem zero_sum_blocks (hx : xs.sum = 0) (ys : List (Matrix (Fin D) (Fin D) ℂ)) :
    leading (xs ++ ys) = leading xs + leading ys := by
  simp [leading_append, hx, pfComm]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
