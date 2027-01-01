/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.DataTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact action and cost of a signed repetition on one work bit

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

/-- A basis column on the combined data and work registers. -/
abbrev column (v : Basis n m) := Qatlib.Foundations.PureStateMath.Ket v

/-- The matrix for a classical network acts on every basis input exactly as
the corresponding reversible program. -/
theorem compute (p : List (Nand n m)) (v : Basis n m) :
    execute (p.map Gate.nand) *ᵥ column v = column (reversibleRun p v) := by
  induction p generalizing v with
  | nil => simp [execute,reversibleRun]
  | cons g p ih =>
    have h : matrix (.nand g) *ᵥ column v = column (g.toggle v) :=
      applyGate_permMatrix_ket g.involutive v
    rw [List.map_cons,execute,← mulVec_mulVec,h,ih]
    rfl

/-- Acting on one selected bit changes only the corresponding scalar. -/
theorem phase_action (v : Basis n m) (i : Fin m) (neg : Bool) :
    matrix (.phase i neg) *ᵥ column v =
      (if v.2 i then turn (signed neg) else 1) • column v := by
  funext w
  rw [matrix,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  by_cases h : w = v
  · subst w
    rfl
  simp [column,ket_ne h]

/-- A positive number of repetitions adds the signed turns. -/
theorem repeated (v : Basis n m) (i : Fin m) (neg : Bool) (k : ℕ) :
    execute (List.replicate k (.phase i neg)) *ᵥ column v =
      (if v.2 i then turn (k*signed neg) else 1) • column v := by
  induction k with
  | zero =>
    have h : turn 0 = 1 := by simpa using turn_int 0
    simp [execute,h]
  | succ k ih =>
    rw [List.replicate_succ,execute,← mulVec_mulVec,phase_action,mulVec_smul,ih,
      smul_smul,Nat.cast_succ,add_mul,one_mul,turn_add]
    cases hv : v.2 i <;> simp [mul_comm]

/-- Compile an integer repetition count with no parameterized phase gates. -/
def repeatPhase (n : ℕ) (i : Fin m) (z : ℤ) : List (Gate n m) :=
  List.replicate z.natAbs (.phase i (decide (z < 0)))

/-- The number of instructions is the absolute exponent. -/
theorem length_repeat (n : ℕ) (i : Fin m) (z : ℤ) :
    (repeatPhase n i z).length = z.natAbs := List.length_replicate

/-- Convert the integer count to the implemented signed angle. -/
theorem signed_count (z : ℤ) :
    (z.natAbs : ℝ)*signed (decide (z < 0)) = (z:ℝ)*alpha := by
  cases z with
  | ofNat k => simp [signed]
  | negSucc k => simp [signed]; ring

/-- Full phase action for any signed count. -/
theorem rotate (v : Basis n m) (i : Fin m) (z : ℤ) :
    execute (repeatPhase n i z) *ᵥ column v =
      (if v.2 i then turn (z*alpha) else 1) • column v := by
  rw [repeatPhase,repeated,signed_count]

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
