/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ElementaryBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Using the cost output directly, without a circuit for the phase angle

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

namespace Cost

open Real
variable {w : Fin b → ℝ} {p : Network n m b} {f h : Reg n → ℝ} {c d L : ℕ}

/-- Decode a signed positional bit string by its fixed bit weights. -/
def decode (w : Fin b → ℝ) (y : Reg b) := ∑ i, if y i then w i else 0

/-- Ordinary little-endian binary words are a special case. -/
theorem unsigned (y : Reg b) :
    decode (fun i => (2:ℝ)^i.val) y = (Nat.ofBits y:ℝ) := (read_integer y).symm

/-- Apply the physical time coefficient to each bit weight, once per sample.
The circuit evaluating the cost does no real arithmetic. -/
theorem weights (w : Fin b → ℝ) (t : ℝ) (y : Reg b) :
    angle t (decode w y) = ∑ i, if y i then angle t (w i) else 0 := by
  rw [decode,angle,Finset.mul_sum,← Finset.sum_neg_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hy : y i <;> simp [angle]

/-- The only classical evaluation assumption is a fixed bit representation of
the *cost*. The same outputs serve all sample times. -/
def Evaluates (p : Network n m b) (w : Fin b → ℝ) (f : Reg n → ℝ) (δ : ℝ) :=
  ∀ x, |decode w (p.bits x) - f x| ≤ δ

/-- A signed representation can be specified by two concatenated unsigned words. -/
def binary (b q : ℕ) (i : Fin (b+b)) : ℝ :=
  Fin.addCases (fun i : Fin b => (2:ℝ)^i.val/2^q)
    (fun i : Fin b => -((2:ℝ)^i.val/2^q)) i

/-- Exact semantics of the positive-minus-negative fixed-point convention. -/
theorem binary_value (b q : ℕ) (y : Reg (b+b)) :
    decode (binary b q) y =
      ((Nat.ofBits (fun i : Fin b => y (Fin.castAdd b i)):ℝ) -
        (Nat.ofBits (fun i : Fin b => y (Fin.natAdd b i)):ℝ)) / 2^q := by
  rw [decode,Fin.sum_univ_add,read_integer,read_integer,sub_div,
    Finset.sum_div,Finset.sum_div,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by simp [binary,ite_div]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [binary,Fin.addCases_right]
    cases h : y (Fin.natAdd b i) <;> simp

/-- A real-valued cost error converts to an angular error with factor |t|. -/
theorem scalar_error (t a c : ℝ) :
    ‖turn (angle t a) - turn (angle t c)‖ ≤ |t| * |a-c| := by
  refine (chord _ _).trans ?_
  rw [angle,angle,← sub_div,show -(t*a) - -(t*c) = -(t*(a-c)) by ring,
    abs_div,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*π),
    mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]

end Cost

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
