/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.ProbabilityDegree
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.HardSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite circuits with fixed interleavings and one data address per input column

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
An independent bound for the query model used here. The cited lower bound in
reference [6] of v1 is attributed separately by the authors.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
variable [DecidableEq I] {u v : Finset I → ℂ}

namespace Degree

/-- The hidden set T comprises the *unmarked* database items. A free gate
is fixed independently of T. A probe may select one of two whole columns
according to the membership of its input address, including disabled controls. -/
inductive Instruction (I J : Type)
  /-- Uncharged, input-independent operator, possibly acting on all the workspace. -/
  | free (A : Matrix J J ℂ)
  /-- Charged operation, including controlled XOR, phase and modular shifts. -/
  | probe (address : J → I) (unmarked marked : Matrix J J ℂ)

/-- Physical matrix at a particular database. -/
def gate (T : Finset I) : Instruction I J → Matrix J J ℂ
  | .free A => A
  | .probe addr A B => Matrix.of fun x y => if addr y ∈ T then A x y else B x y

/-- Cost of one instruction. -/
def fee : Instruction I J → ℕ
  | .free _ => 0
  | .probe _ _ _ => 1

/-- The signal from one address is affine in just its own bit. -/
theorem local_bit (i : I) (a b : ℂ) :
    (fun S : Finset I => if i ∈ S then a else b) ∈ level I 1 := by
  have he : (fun S : Finset I => if i ∈ S then a else b) =
      (fun _ => b) + (a-b) • bit i := by
    funext S
    by_cases h : i ∈ S <;> simp [bit,h]
  rw [he]
  exact (level I 1).add_mem (constant _ _) ((level I 1).smul_mem _ (input _))

/-- No assumptions about normalization or unitarity are needed to bound degree. -/
theorem entry (c : Instruction I J) (x y : J) :
    (fun S => gate S c x y) ∈ level I (fee c) := by
  cases c with
  | free A => exact constant (A x y) 0
  | probe g A B => exact local_bit (g y) (A x y) (B x y)

/-- Total query budget. -/
def cost : List (Instruction I J) → ℕ
  | [] => 0
  | c :: w => fee c + cost w

/-- Matrix action in chronological order, with arbitrary work registers. -/
def execute [Fintype J] (T : Finset I) : List (Instruction I J) → QState J → QState J
  | [], v => v
  | c :: w, v => execute T w (gate T c *ᵥ v)

/-- A single charged query increases each amplitude degree by at most one. -/
theorem action [Fintype J] (c : Instruction I J) {w : Finset I → QState J}
    (hw : ∀ y, (fun S => w S y) ∈ level I n) (x : J) :
    (fun S => (gate S c *ᵥ w S) x) ∈ level I (fee c+n) := by
  let g (y : J) := (fun S => gate S c x y) * (fun S => w S y)
  have he : (fun S => (gate S c *ᵥ w S) x) = ∑ y, g y := by
    funext S
    simp [g,mulVec_apply_eq_sum,Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun y _ => product (entry c x y) (hw y)

end Degree

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
