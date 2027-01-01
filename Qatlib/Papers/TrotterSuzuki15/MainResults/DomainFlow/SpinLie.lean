/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.SpinLadder
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The real su(2) closure of the two active spin generators
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Spin


/-- The diagonal component in the magnetic basis. -/
def magnetic (N : ℕ) : SpinOp N :=
  diagonal (fun j => (j.val : ℂ) - (N:ℂ)/2)

/-- The commutator of the ladder operators has the full spin
diagonal, including both endpoint weights. -/
theorem ladder_bracket (N : ℕ) :
    pfComm (lowering N) (lowering N)ᴴ = -(magnetic N + magnetic N) := by
  rw [pfComm,lower_raise,raise_lower]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [magnetic,Matrix.sub_apply,Matrix.neg_apply,Matrix.add_apply,
      Matrix.diagonal_apply_eq,weight]
    push_cast
    ring
  simp [magnetic,Matrix.diagonal_apply_ne _ h]

/-- The magnetic diagonal has unit spacing. -/
theorem lower_magnetic (N : ℕ) :
    pfComm (lowering N) (magnetic N) = lowering N := by
  ext i j
  rw [pfComm,magnetic,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : j.val = i.val+1
  · simp only [lowering,h,Nat.cast_add,Nat.cast_one]
    ring
  simp [lowering,h]

/-- The adjoint ladder has the opposite bracket with the magnetic
diagonal. -/
theorem raise_magnetic (N : ℕ) :
    pfComm (lowering N)ᴴ (magnetic N) = -(lowering N)ᴴ := by
  have he : (magnetic N)ᴴ = magnetic N := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [magnetic]
    simp [magnetic,Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hh := congrArg Matrix.conjTranspose (lower_magnetic N)
  rw [pfComm,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,he] at hh
  rw [pfComm,← neg_sub,hh]

/-- Complex scalar factors multiply in the ordinary bracket. -/
theorem scalar_bracket {N : ℕ} (A B : SpinOp N) (z w : ℂ) :
    pfComm (z • A) (w • B) = (z*w) • pfComm A B := by
  simp only [pfComm,mul_smul_comm,smul_mul_assoc,smul_sub,mul_smul]
  simp only [smul_comm z w]

/-- The two signed components −iJx and −iJy. -/
def first (N : ℕ) : SpinOp N := (-Complex.I/2) • (lowering N + (lowering N)ᴴ)

/-- The second active summand −iJy. -/
def second (N : ℕ) : SpinOp N := (1/2:ℂ) • (lowering N - (lowering N)ᴴ)

/-- The closing direction −iJz. -/
def third (N : ℕ) : SpinOp N := (-Complex.I) • magnetic N

/-- The first two components produce the magnetic direction. -/
theorem first_second (N : ℕ) : pfComm (first N) (second N) = third N := by
  have h (L : SpinOp N) : pfComm (L + Lᴴ) (L - Lᴴ) =
      -(pfComm L Lᴴ + pfComm L Lᴴ) := by unfold pfComm; noncomm_ring
  rw [first,second,third,scalar_bracket,h,ladder_bracket]
  ext i j
  simp only [Matrix.smul_apply,Matrix.neg_apply,Matrix.add_apply,smul_eq_mul]
  ring

/-- The bracket with the magnetic direction rotates the first
component to the negative second direction. -/
theorem first_third (N : ℕ) : pfComm (first N) (third N) = -second N := by
  have h (L M : SpinOp N) : pfComm (L + Lᴴ) M = pfComm L M + pfComm Lᴴ M := by
    unfold pfComm; noncomm_ring
  rw [first,third,second,scalar_bracket,h,lower_magnetic,raise_magnetic,
    ← sub_eq_add_neg,← neg_smul]
  congr 1
  rw [neg_div,neg_mul_neg,div_mul_eq_mul_div,← sq,Complex.I_sq]
  ring

/-- The remaining positive cyclic bracket. -/
theorem second_third (N : ℕ) : pfComm (second N) (third N) = first N := by
  have h (L M : SpinOp N) : pfComm (L - Lᴴ) M = pfComm L M - pfComm Lᴴ M := by
    unfold pfComm; noncomm_ring
  rw [second,third,first,scalar_bracket,h,lower_magnetic,raise_magnetic,sub_neg_eq_add]
  congr 1
  ring

end Spin

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
