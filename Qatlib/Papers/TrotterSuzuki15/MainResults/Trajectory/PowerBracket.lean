/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Weyl
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Growing factors in polynomial commutators of the two canonical coordinates
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- Leibniz rule for multiplication in the outer argument. -/
theorem bracket_mul (X Y Z : End) :
    bracket (X*Y) Z = X * bracket Y Z + bracket X Z * Y := by
  apply LinearMap.ext
  intro v
  simp only [bracket,Module.End.mul_apply,LinearMap.sub_apply,LinearMap.add_apply,map_sub]
  abel

/-- Leibniz rule for multiplication in the inner argument. -/
theorem bracket_prod (X Y Z : End) :
    bracket X (Y*Z) = bracket X Y * Z + Y * bracket X Z := by
  apply LinearMap.ext
  intro v
  simp only [bracket,Module.End.mul_apply,LinearMap.sub_apply,LinearMap.add_apply,map_sub]
  abel

/-- Additivity in the inner argument of an algebraic bracket. -/
theorem bracket_sum (X Y Z : End) :
    bracket X (Y+Z) = bracket X Y + bracket X Z := by
  unfold bracket
  noncomm_ring

/-- Scalars pull out of the inner argument of the domain bracket. -/
theorem bracket_const (X Y : End) (c : ℂ) :
    bracket X (c • Y) = c • bracket X Y := by
  simpa only [one_smul,one_mul] using bracket_smul 1 c X Y

/-- Reversing the two arguments reverses the sign. -/
theorem bracket_flip (X Y : End) : bracket X Y = -bracket Y X := by
  exact (neg_sub (Y * X) (X * Y)).symm

/-- Powers of the same coordinate commute. -/
theorem bracket_powers (j k : ℕ) : bracket (Q^j) (Q^k) = 0 := by
  rw [bracket,← pow_add,← pow_add,Nat.add_comm]
  exact sub_self (Q ^ (k+j))

/-- The coefficient in a single commutation with momentum grows
linearly with the exponent of the position monomial. -/
theorem power_momentum (n : ℕ) :
    bracket (Q^(n+1)) R = (2*((n:ℂ)+1)) • Q^n := by
  induction n with
  | zero => simpa using QR
  | succ n ih =>
    rw [pow_succ' Q (n+1),bracket_mul,ih,QR,mul_smul_comm,smul_mul_assoc,
      one_mul,← pow_succ',← add_smul]
    congr 1
    push_cast
    ring

/-- Commuting the momentum square against a monomial inserts one
momentum and lowers its position degree by one. -/
theorem momentum_square (n : ℕ) :
    bracket (R^2) (Q^(n+1)) =
      (-(2*((n:ℂ)+1))) • (R * Q^n + Q^n * R) := by
  have he : bracket R (Q^(n+1)) = -(2*((n:ℂ)+1)) • Q^n := by
    rw [bracket_flip R,power_momentum]
    exact (neg_smul (2*((n:ℂ)+1)) (Q^n)).symm
  rw [sq,bracket_mul,he,
    mul_smul_comm,smul_mul_assoc,← smul_add]

/-- Two brackets with the sextic and kinetic coordinates return a
pure position power, including the full growing coefficient. -/
theorem sextic_double (n : ℕ) :
    bracket (Q^6) (bracket (R^2) (Q^(n+1))) =
      (-(48*((n:ℂ)+1))) • Q^(n+5) := by
  have h6 : bracket (Q^6) R = (12:ℂ) • Q^5 := by
    have hh := power_momentum 5
    norm_num at hh
    exact hh
  rw [momentum_square,bracket_const,bracket_sum,bracket_prod,bracket_prod,
    h6,bracket_powers,mul_zero,add_zero,zero_mul,zero_add,
    smul_mul_assoc,mul_smul_comm,← pow_add,← pow_add,Nat.add_comm 5 n,← add_smul,smul_smul]
  congr 1
  ring

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
