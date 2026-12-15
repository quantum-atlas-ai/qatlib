/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.OpenSieve.NonabelianSieve
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Reflection matrices in dihedral coordinates

[ChildsVanDam2010], Appendix B.3, (B9), (B14), and (B15), uses the
coordinates of a rotation followed by an optional reflection. The reflection
printed in (B15) has the negative phase in both off-diagonal entries. Its
square at a quarter turn contradicts the group law. Keeping (B14) fixes the
upper right entry of the reflection matrix for every frequency.
[Fixed preprint](https://arxiv.org/abs/0812.0380v1).
-/

public section

set_option autoImplicit false
open Matrix Complex

namespace Qatlib.Papers.AlgebraicProb08.MainResults

/-- The product on rotation and reflection coordinates in equation (B9). -/
def dihedralProduct {n : ℕ} (p q : ZMod n × Bool) : ZMod n × Bool :=
  (p.1 + (if p.2 then -q.1 else q.1), xor p.2 q.2)

/-- The displayed matrix in (B15), with the same sign on both off-diagonal entries. -/
noncomputable def printedReflection (angle : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.exp (-angle); Complex.exp (-angle), 0]

/-- In the eight-element group, taking frequency and coordinate equal to one gives
an involution whose printed matrix squares to minus the identity. -/
theorem printed_reflection_quarter_turn :
    dihedralProduct ((1 : ZMod 4), true) (1, true) = (0, false) ∧
    printedReflection (Real.pi / 2 * I) ^ 2 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    printedReflection (Real.pi / 2 * I) ^ 2 ≠ 1 := by
  have hsq : printedReflection (Real.pi / 2 * I) ^ 2 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [printedReflection, pow_two, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  refine ⟨by simp [dihedralProduct], hsq, ?_⟩
  rw [hsq]
  intro h
  have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
  norm_num at hh

open Qatlib.Concepts.HspRecovery.OpenSieve.MatrixBlocks

/-- In the multiplicative block built from (B14) and the zero-coordinate reflection,
the upper right entry has the positive phase. The lower left has its inverse. -/
theorem corrected_reflection_entries {n : ℕ} [NeZero n] (h x : ZMod n) :
    pairBlock h x true false true = ZMod.stdAddChar (h * x) ∧
    pairBlock h x true true false = (ZMod.stdAddChar (h * x))⁻¹ ∧
    pairBlock h x true false false = 0 ∧ pairBlock h x true true true = 0 := by
  simp [pairBlock_false_row, pairBlock_true_row, neg_mul, AddChar.map_neg_eq_inv]

/-- For every cyclic frequency the corrected reflection is an involution, as required by
(B9); the product is computed by the dihedral block representation. -/
theorem corrected_reflection_square {n : ℕ} [NeZero n] (h x : ZMod n) :
    pairBlock h x true ^ 2 = 1 := by
  rw [pow_two, pairBlock_mul]
  simp [pairBlock, rotation]

end Qatlib.Papers.AlgebraicProb08.MainResults
