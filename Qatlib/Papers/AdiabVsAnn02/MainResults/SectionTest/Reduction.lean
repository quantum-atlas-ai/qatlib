/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Border
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A terminating check of the whole sequence of band eliminations

These finite Hermite tests concern the coefficient in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m : ℕ} {a b c d x y z h t : ℝ}
variable {f g : ℕ → ℝ} {P Q : Digits} {A B E F D J : ℤ}
variable {v w : List ℤ} {q : Bool}

/-- Integer test at the end of the scan. No live mode may remain
and the scalar coefficient divided by D must be nonnegative. -/
def finish (D : ℤ) (M : Block) : Bool :=
  M.same (scalarBlock M.zz) && decide (0 ≤ M.zz*D)

/-- Scan n rows beginning at j. The padded slots zero and one are
dropped. Every other row uses one exact signed pivot. -/
def scan (rows : ℕ → Term) : ℕ → ℕ → ℤ → Block → Bool → Bool
  | 0, _, D, M, _ => finish D M
  | n+1, j, D, M, free =>
    let V := (rows j).insert D M
    if j < 2 then scan rows n (j+1) D V.rest free
    else V.allowed D free && scan rows n (j+1) V.pivot (V.next D) (V.remaining D free)

/-- Real variables in a five-slot boundary state. -/
def Block.bound (M : Block) (f : ℕ → ℝ) (j : ℕ) (z : ℝ) :=
  M.value (f j) (f (j+1)) (f (j+2)) (f (j+3)) z

/-- An incoming row, before dividing or dropping a pivot. -/
def Term.bound (R : Term) (f : ℕ → ℝ) (j : ℕ) (z : ℝ) :=
  R.value (f j) (f (j+1)) (f (j+2)) (f (j+3)) (f (j+4)) z

/-- The real value still to be added to the state. -/
def pending (rows : ℕ → Term) (f : ℕ → ℝ) (z : ℝ) (j n : ℕ) :=
  ∑ i ∈ range n, (rows (j+i)).bound f (j+i) z

/-- Split off the first term of a nonempty scan. -/
theorem pending_succ (rows : ℕ → Term) (f : ℕ → ℝ) (z : ℝ) (j n : ℕ) :
    pending rows f z j (n+1) =
      (rows j).bound f j z+pending rows f z (j+1) n := by
  rw [pending,pending,sum_range_succ',add_comm]
  simp only [Nat.add_zero]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by rw [show j+(i+1) = j+1+i by omega])

/-- A passed terminal state has nonnegative value at every real input. -/
theorem finish_value {M : Block} (hd : D ≠ 0) (h : finish D M = true)
    (f : ℕ → ℝ) (j : ℕ) (z : ℝ) : 0 ≤ M.bound f j z/D := by
  simp only [finish,Bool.and_eq_true,Block.same_iff,decide_eq_true_eq] at h
  have hv : (0:ℝ) ≤ M.zz*(D:ℝ) := by exact_mod_cast h.2
  have hp : (0:ℝ) < (D:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hd)
  conv_rhs => lhs;rw [h.1,Block.bound,scalar_value]
  apply nonneg_of_mul_nonneg_left _ hp
  convert mul_nonneg hv (sq_nonneg z) using 1
  have hu : (D:ℝ) ≠ 0 := by exact_mod_cast hd
  field_simp

/-- Division by D converts an insertion back to ordinary real addition. -/
theorem insertion (R : Term) (hd : D ≠ 0) (M : Block) (f : ℕ → ℝ) (j : ℕ) (z : ℝ) :
    (R.insert D M).value (f j) (f (j+1)) (f (j+2)) (f (j+3)) (f (j+4)) z/D =
      M.bound f j z/D+R.bound f j z := by
  rw [Term.insert_value,add_div,mul_div_cancel_left₀ _ (show (D:ℝ) ≠ 0 by exact_mod_cast hd)]
  rfl

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
