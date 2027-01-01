/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.PowerBracket
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit sextic commutator sequence with factorially growing coefficients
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


/-- The two skew generators of the sextic example on the invariant
polynomial domain, with the source factor of one half. -/
def sextic : End := (-Complex.I/2) • position^6

/-- The kinetic generator −ip²/2 on the same domain. -/
def free : End := (-Complex.I/2) • momentum^2

/-- The conversion of the sextic term to unnormalized ladders. -/
theorem sextic_eq : sextic = (-Complex.I/16) • Q^6 := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h6 : (Real.sqrt 2 : ℂ)^6 = 8 := by
    change (Real.sqrt 2 : ℂ)^(2*3) = 8
    rw [pow_mul,h]
    norm_num
  rw [sextic,position,smul_pow,smul_smul,inv_pow,h6]
  congr 1
  ring

/-- The conversion of the kinetic term to unnormalized ladders. -/
theorem free_eq : free = (Complex.I/4) • R^2 := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [free,momentum,smul_pow,smul_smul,mul_pow,Complex.I_sq,inv_pow,h]
  congr 1
  ring

/-- Degree and scalar multiplier of one alternating pair of physical
brackets at the current degree n+1. -/
theorem alternating_step (n : ℕ) (z : ℂ) :
    bracket sextic (bracket free (z • Q^(n+1))) =
      (-(3/4:ℂ)*((n:ℂ)+1)*z) • Q^(n+5) := by
  rw [sextic_eq,free_eq,bracket_smul,bracket_smul,sextic_double,smul_smul]
  congr 1
  linear_combination 3/4 * ((n:ℂ)+1) * z * Complex.I_sq

/-- The nested commutator convention with an initial seed and a
list of successive outer brackets, the same indexing as β_{j+1}. -/
def nested (A : End) (w : List End) := w.foldl (fun Z Y => bracket Y Z) A

/-- An allowed length-2n alternating sequence of the two summands. -/
def alternating : ℕ → List End
  | 0 => []
  | n+1 => alternating n ++ [free,sextic]

/-- The counted bracket number is exactly twice the number of pairs. -/
theorem alternating_count (n : ℕ) : (alternating n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [alternating,ih]; omega

/-- Every bracket in the witness uses an active summand. -/
theorem alternating_mem (n : ℕ) : ∀ X ∈ alternating n, X ∈ [sextic,free] := by
  induction n with
  | zero => simp [alternating]
  | succ n ih =>
    intro X hx
    rw [alternating,List.mem_append] at hx
    rcases hx with hx|hx
    · exact ih X hx
    simpa [or_comm] using hx

/-- The exact scalar multiplying the extremal monomial. -/
def multiplier : ℕ → ℂ
  | 0 => -Complex.I/16
  | n+1 => -(3/4:ℂ)*((4*n:ℂ)+6)*multiplier n

/-- The alternating bracket is a pure monomial of degree 4n+6.
Its scalar multiplier cannot be discarded in a norm estimate. -/
theorem alternating_eq (n : ℕ) : nested sextic (alternating n) =
    multiplier n • Q^(4*n+6) := by
  induction n with
  | zero => exact sextic_eq
  | succ n ih =>
    have he : nested sextic (alternating (n+1)) =
        bracket sextic (bracket free (nested sextic (alternating n))) := by
      rw [alternating,nested,List.foldl_append]
      rfl
    rw [he,ih,alternating_step (4*n+5),multiplier]
    rw [show 4*(n+1)+6 = 4*n+5+5 by omega]
    congr 1
    push_cast
    ring

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
