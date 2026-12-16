/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The exponential of a complex matrix squaring to the identity

This module preserves the names used by existing consumers.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.ThermalDrift26.ThermalSampling

open Qatlib Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- For an idempotent matrix `P` and complex scalar `t`, `exp(t*P) = I + (exp(t)-1)*P`. -/
private theorem exp_idempotent {d : ℕ} (P : Qatlib.Foundations.PureStateMath.Operator d) (hP : IsIdempotentElem P) (t : ℂ) :
    NormedSpace.exp (t • P) = 1 + (Complex.exp t - 1) • P := by
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) t).smul_const P
  have hz := hasSum_ite_eq (0 : ℕ) ((1 : Qatlib.Foundations.PureStateMath.Operator d) - P)
  have hsum := hs.add hz
  have he : (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (t • P) ^ n) =
      (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • t ^ n) • P + if n = 0 then 1 - P else 0) := by
    funext n
    cases n with
    | zero => simp
    | succ n => simp [smul_pow, hP.pow_succ_eq, smul_smul]
  have hm := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • P)
  rw [he] at hm
  have hu := hm.unique hsum
  rw [← Complex.exp_eq_exp_ℂ] at hu
  calc
    _ = Complex.exp t • P + (1 - P) := hu
    _ = _ := by
      simp only [sub_smul, one_smul]
      abel

/-- For any complex matrix `S` satisfying `S*S = I`, its exponential is `exp(t*S) = cosh(t)*I +
sinh(t)*S` for every complex `t`. -/
theorem reflection_exp {d : ℕ} (S : Qatlib.Foundations.PureStateMath.Operator d) (hS : S * S = 1) (t : ℂ) :
    NormedSpace.exp (t • S) = Complex.cosh t • (1 : Qatlib.Foundations.PureStateMath.Operator d) + Complex.sinh t • S := by
  let P : Qatlib.Foundations.PureStateMath.Operator d := (1 / 2 : ℂ) • (1 + S)
  let Q : Qatlib.Foundations.PureStateMath.Operator d := (1 / 2 : ℂ) • (1 - S)
  have hP : IsIdempotentElem P := by
    change P * P = P
    dsimp [P]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hS]
    ext i k
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hQ : IsIdempotentElem Q := by
    change Q * Q = Q
    dsimp [Q]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hS]
    ext i k
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hPQ : P * Q = 0 := by
    dsimp [P, Q]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hS]
    ext i k
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
        smul_eq_mul]
    ring
  have hQP : Q * P = 0 := by
    dsimp [P, Q]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hS]
    ext i k
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
        smul_eq_mul]
    ring
  have hx : t • S = t • P + (-t) • Q := by
    dsimp [P, Q]
    ext i k
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hc : Commute (t • P) ((-t) • Q) := by
    change (t • P) * ((-t) • Q) = ((-t) • Q) * (t • P)
    simp only [Matrix.smul_mul, Matrix.mul_smul, hPQ, hQP, smul_zero]
  calc
    _ = NormedSpace.exp (t • P + (-t) • Q) := congrArg NormedSpace.exp hx
    _ = _ := Matrix.exp_add_of_commute _ _ hc
    _ = (1 + (Complex.exp t - 1) • P) * (1 + (Complex.exp (-t) - 1) • Q) :=
      congrArg₂ (· * ·) (exp_idempotent P hP t) (exp_idempotent Q hQ (-t))
    _ = _ := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hPQ, smul_zero, add_zero]
      dsimp [P, Q]
      ext i k
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.cosh, Complex.sinh]
      ring

end Qatlib.Papers.ThermalDrift26.ThermalSampling
