/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagSector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Multiplication and compression inside a fixed flag sector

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

/-- A data operator extended by zero on the opposite flag. -/
def sector (b : Fin 2) (X : Operator D) : Operator (2*D) :=
  leg D b * X * (leg D b)ᴴ

/-- The extension is complex linear, including on arbitrary off-diagonal inputs. -/
def includeMap (b : Fin 2) (D : ℕ) : Operator D →ₗ[ℂ] Operator (2*D) where
  toFun := sector b
  map_add' := by intros; simp only [sector,Matrix.mul_add,Matrix.add_mul]
  map_smul' := by intros; simp only [sector,Matrix.mul_smul,Matrix.smul_mul, RingHom.id_apply]

/-- Inclusion followed by restriction to the same sector is the identity. -/
theorem extract (b : Fin 2) (A : Operator D) :
    (leg D b)ᴴ * sector b A * leg D b = A := by
  simp only [sector,Matrix.mul_assoc,read_leg,ite_true,Matrix.mul_one]
  rw [←Matrix.mul_assoc,read_leg,ite_eq_left rfl,Matrix.one_mul]

/-- Multiplication in a fixed corner commutes with the inclusion. -/
theorem sector_mul (b : Fin 2) (A B : Operator D) :
    sector b A * sector b B = sector b (A*B) := by
  simp only [sector,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (leg D b)ᴴ (leg D b),read_leg,ite_eq_left rfl,Matrix.one_mul]

/-- Multiplication across distinct corners vanishes for any pair of data operators. -/
theorem cross {b c : Fin 2} (h : b ≠ c) (A B : Operator D) :
    sector b A * sector c B = 0 := by
  simp only [sector,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (leg D b)ᴴ (leg D c),read_leg,ite_eq_right h,Matrix.zero_mul,
    Matrix.mul_zero,Matrix.mul_zero]

/-- The inclusion commutes with adjoints. -/
theorem adjoint (b : Fin 2) (A : Operator D) :
    (sector b A)ᴴ = sector b Aᴴ := by
  simp only [sector,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

/-- Evaluation in the natural flag basis. -/
theorem entry_sector (b c f : Fin 2) (A : Operator D) (x y : Fin D) :
    sector f A (address b x) (address c y) =
      if b = f ∧ c = f then A x y else 0 := by
  by_cases h : b = f <;> by_cases k : c = f <;>
    simp [sector,leg,Matrix.mul_apply,address_eq,h,k]

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
