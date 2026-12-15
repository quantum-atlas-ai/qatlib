/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Qatlib.Concepts.Optimization.Discrete.BinaryOptEncode.ExactGadgets.LocalGadgets
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# A shared product ancilla in the testing Hamiltonian

[PudenzLidar2013], §V.E, Eqs. (79)–(83), uses one product ancilla across several
reward terms. Holding the other bits fixed, every term involving that ancilla is a
coefficient times its Pauli Z eigenvalue. The sum of their absolute coefficients bounds
the reward change from changing that bit. All energies here are on computational basis states.
-/

@[expose] public section

namespace Qatlib.Papers.AdiabLearn11.PenaltyGadgets

open Qatlib.Concepts.BinaryOptEncode.ExactGadgets
open scoped BigOperators

/-- The Pauli Z eigenvalue on a Boolean computational basis state. -/
def pauliValue (b : Bool) : ℝ := 1 - 2 * bitValue b

/-- Exact two-local Pauli expansion of the Boolean product penalty in Eq. (79). -/
theorem rosenberg_pauli_expansion (x y a : Bool) :
    rosenberg x y a = 3/4 + (pauliValue x + pauliValue y)/4 - pauliValue a/2
      + pauliValue x * pauliValue y / 4 -
        (pauliValue x * pauliValue a + pauliValue y * pauliValue a) / 2 := by
  cases x <;> cases y <;> cases a <;> norm_num [rosenberg, pauliValue, bitValue]

/-- The three single-site signs in the printed Eq. (81) give energy one on a
valid ancilla assignment where Eq. (79) has energy zero. -/
theorem printed_penalty_on_valid_assignment :
    let x := pauliValue true
    let y := pauliValue false
    let a := pauliValue false
    rosenberg true false false = 0 ∧
      x*y/4 - x*a/2 - y*a/2 - x/4 - y/4 + a/2 + 3/4 = 1 := by
  norm_num [rosenberg, pauliValue, bitValue]

/-- A coefficient exceeding twice the sum of the incident absolute reward coefficients
makes the correct product the unique minimizing choice of this shared ancilla. -/
theorem shared_penalty_unique {m : ℕ} (w : Fin m → ℝ) (C penalty : ℝ)
    (hweight : 2 * ∑ j, |w j| < penalty) (x y a : Bool) (ha : a ≠ (x && y)) :
    C + ∑ j, w j * pauliValue (x && y) <
      C + ∑ j, w j * pauliValue a + penalty * rosenberg x y a := by
  let b := ∑ j, w j
  have hsum : |b| ≤ ∑ j, |w j| := Finset.abs_sum_le_sum_abs _ _
  have hp : |-(2*b)| < penalty := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  obtain ⟨hlo, heq⟩ := rosenberg_substitution x y a (C+b) (-(2*b)) penalty hp
  have hlt := lt_of_le_of_ne hlo (fun h => ha (heq.mp h))
  have hb : bitValue (x && y) = bitValue x * bitValue y := by
    cases x <;> cases y <;> norm_num [bitValue]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  change C + b * pauliValue (x && y) < C + b * pauliValue a + penalty * rosenberg x y a
  simp only [pauliValue, hb]
  linarith

end Qatlib.Papers.AdiabLearn11.PenaltyGadgets
