/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Apply a padded operator to the active corner

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m q : ℕ} {A B : Operator D} {u t ε : ℝ}


namespace Padding

/-- Additivity of the active corner. -/
theorem sector_add (A B : Operator D) :
    sector 0 A + sector 0 B = sector 0 (A+B) :=
  ((includeMap 0 D).map_add A B).symm

/-- Subtraction commutes with the active corner. -/
theorem sector_sub (A B : Operator D) :
    sector 0 A - sector 0 B = sector 0 (A-B) :=
  (map_sub (includeMap 0 D) A B).symm

/-- Complex homogeneity of the active corner. -/
theorem sector_smul (z : ℂ) (A : Operator D) :
    z • sector 0 A = sector 0 (z • A) :=
  (map_smul (includeMap 0 D) z A).symm

/-- A list of active corners can be accumulated before or after inclusion. -/
theorem sector_sum (f : Fin m → Operator D) :
    ∑ i, sector 0 (f i) = sector 0 (∑ i, f i) :=
  (map_sum (includeMap 0 D) f Finset.univ).symm

/-- Left multiplication on an arbitrary active input. -/
theorem left (A X : Operator D) : pad A * sector 0 X = sector 0 (A*X) := by
  rw [pad,Matrix.add_mul,sector_mul,cross (by decide : (1 : Fin 2) ≠ 0),add_zero]

/-- Right multiplication on an arbitrary active input. -/
theorem right (A X : Operator D) : sector 0 X * pad A = sector 0 (X*A) := by
  rw [pad,Matrix.mul_add,sector_mul,cross (by decide : (0 : Fin 2) ≠ 1),add_zero]

/-- Multiplication of padded operators preserves the identity sector. -/
theorem product (A B : Operator D) : pad A * pad B = pad (A*B) := by
  rw [pad,pad,add_mul,mul_add,mul_add,cross (by decide : (1 : Fin 2) ≠ 0),
    cross (by decide : (0 : Fin 2) ≠ 1),add_zero,zero_add,sector_mul,sector_mul,one_mul,pad]

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
