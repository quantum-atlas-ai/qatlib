/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Entire nonnegative coefficient sequences
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}


/-- A sequence of nonnegative real power series coefficients
with bounded terms on every fixed positive radius. -/
def Coefficients (a : ℕ → ℝ) :=
  (∀ n, 0 ≤ a n) ∧ ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, a n*R^n ≤ C

/-- Coefficients of the formal derivative. -/
def differentiated (a : ℕ → ℝ) (n : ℕ) := ((n:ℝ)+1)*a (n+1)

/-- The real function defined by the coefficient sequence. -/
def value (a : ℕ → ℝ) (x : ℝ) := ∑' n, a n*x^n

variable {a : ℕ → ℝ}

/-- A linear factor is absorbed by doubling the auxiliary
radius of convergence. -/
theorem linear_factor (n : ℕ) : (n:ℝ)+1 ≤ 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Formal differentiation preserves the radius condition. -/
theorem Coefficients.derivative (h : Coefficients a) : Coefficients (differentiated a) := by
  refine ⟨fun n => mul_nonneg (by positivity) (h.1 _),fun R hR => ?_⟩
  have hR₀ := zero_le_one.trans hR
  obtain ⟨C,hC,hb⟩ := h.2 (2*R) (by linarith)
  refine ⟨C,hC,fun n => ?_⟩
  rw [differentiated,mul_comm _ (a _),mul_assoc]
  refine le_trans ?_ (hb (n+1))
  apply mul_le_mul_of_nonneg_left _ (h.1 _)
  calc
    _ ≤ 2^n * R^n := mul_le_mul_of_nonneg_right (linear_factor n) (by positivity)
    _ = (2*R)^n := (mul_pow _ _ _).symm
    _ ≤ (2*R)^(n+1) := pow_le_pow_right₀ (by linarith) (by omega)

/-- Absolute convergence of the series at any real argument. -/
theorem Coefficients.converges (h : Coefficients a) (x : ℝ) :
    Summable fun n => a n*x^n := by
  let R := max 1 |x|
  have hR : 1 ≤ R := le_max_left _ _
  have hR₀ := zero_le_one.trans hR
  obtain ⟨C,hC,hb⟩ := h.2 (2*R) (by linarith)
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left C
  refine Summable.of_norm_bounded hs (fun n => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.1 _),abs_pow]
  calc
    _ ≤ a n * R^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) n) (h.1 n)
    _ = a n*(2*R)^n * (1/2:ℝ)^n := by rw [mul_assoc,← mul_pow]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb n) (by positivity)

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
