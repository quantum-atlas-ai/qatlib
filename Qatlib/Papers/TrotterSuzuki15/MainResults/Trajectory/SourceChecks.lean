/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.PowerBracket
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Rate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Constant term, floor interpolation and polynomial recurrence checks
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- The degree-zero term immediately before Eq. (9) is the
conjugated input operator itself. -/
theorem conjugation_constant (A B : Matrix I I ℂ) : pfConjExp A B 0 = B := by
  simp [pfConjExp]

/-- Even a nonzero skew-Hermitian generator need not give the
identity at zero conjugating time. -/
theorem constant_counterexample :
    ∃ A : Matrix (Fin 1) (Fin 1) ℂ, Aᴴ = -A ∧ A ≠ 0 ∧ pfConjExp A A 0 ≠ 1 := by
  let A := Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  refine ⟨A,?_,?_,?_⟩
  · simp [A,Matrix.conjTranspose_smul]
  · simp [A]
  rw [conjugation_constant]
  intro h
  have hh := congrArg (fun X : Matrix (Fin 1) (Fin 1) ℂ => (X 0 0).re) h
  simp [A] at hh

/-- The floor interpolation in the Stirling argument before (12)
fails already for L=5, p=2, Nₚ=50 and j=98. The independent
factorial comparison in weight_le_factor avoids this interpolation. -/
theorem floor_interpolation_fails :
    2*5*5^(2-1 : ℕ) = (50:ℕ) ∧ (98+1)/50 = (1:ℕ) ∧
    (3*50/98 : ℝ)^(98/50:ℝ) < (Real.exp 1 / 1)^1 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  have hs := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3*50/98)
    (by norm_num : (98/50:ℝ) ≤ ((2:ℕ):ℝ))
  rw [Real.rpow_natCast] at hs
  exact hs.trans_lt (by norm_num; linarith [Real.exp_one_gt_d9])

namespace Fock

/-- The coefficient when incrementing the exponent of x in the
monomial bracket is the momentum exponent m. -/
theorem position_momentum_power (m : ℕ) :
    bracket position (momentum^(m+1)) = (((m:ℂ)+1)*Complex.I) • momentum^m := by
  induction m with
  | zero => simpa using CCR
  | succ n ih =>
    rw [pow_succ' momentum (n+1),bracket_prod,CCR,ih,smul_mul_assoc,mul_smul_comm,
      one_mul,← pow_succ',← add_smul]
    congr 1
    push_cast
    ring

/-- Corrected second induction identity from the discussion of
Eq. (16), indexed so that the momentum power is m+1. -/
theorem increment_position (k l m : ℕ) :
    bracket (position^(k+1)) (position^l * momentum^(m+1)) =
      position * bracket (position^k) (position^l * momentum^(m+1)) +
      (((m:ℂ)+1)*Complex.I) • (position^l * momentum^m * position^k) := by
  have he : bracket position (position^l) = 0 := by
    rw [bracket,← pow_succ',← pow_succ]
    exact sub_self (position^(l+1))
  rw [pow_succ' position k,bracket_mul,bracket_prod position (position^l),
    he,position_momentum_power,zero_mul,zero_add,mul_smul_comm,smul_mul_assoc]

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
