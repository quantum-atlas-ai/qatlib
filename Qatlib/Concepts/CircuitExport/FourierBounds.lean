/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CircuitExport.Reversible
public import Qatlib.Foundations.OperatorErrors.OperatorError
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! Error certificates for the decimal Fourier rotations produced by the static exporter. -/

namespace Qatlib.Concepts.CircuitExport

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.OperatorErrors.OperatorError
open scoped Matrix.Norms.L2Operator Classical

/-- Every emitted rotation lies within two micro-radians of the requested Fourier angle. -/
theorem fourierAngle_error (d : Nat) :
    |(fourierAngle d : ℝ) - Real.pi / (2 : ℝ)^d| ≤ 2 / 1000000 := by
  let den := 2 ^ d
  let q := 3141592 / den
  have hpos : 0 < den := Nat.two_pow_pos _
  have hlo : (q : ℝ) * den ≤ 3141592 := by exact_mod_cast Nat.div_mul_le_self 3141592 den
  have hhi : (3141592 : ℝ) < q * (den : ℝ) + den := by
    exact_mod_cast Nat.lt_div_mul_add (a := 3141592) hpos
  have hden : (1 : ℝ) ≤ den := by exact_mod_cast hpos
  have positive : (0 : ℝ) < den := lt_of_lt_of_le zero_lt_one hden
  have castAngle : (fourierAngle d : ℝ) = (q : ℝ) / 1000000 := by
    simp [fourierAngle, q, den]
  rw [castAngle, abs_le, show (2 : ℝ)^d = (den : ℝ) by simp [den]]
  change -(2 / 1000000 : ℝ) ≤ (q : ℝ)/1000000 - Real.pi/(den : ℝ) ∧
    (q : ℝ)/1000000 - Real.pi/(den : ℝ) ≤ 2/1000000
  constructor <;> field_simp <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]

/-- The phase factor of a numeric rotation is Lipschitz with constant one in radians. -/
theorem phase_distance (a b : ℝ) :
    ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ≤ |a-b| := by
  have factor : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      (Complex.exp (Complex.I * ((a-b : ℝ) : ℂ)) - 1) * Complex.exp (b * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [factor, norm_mul, mul_comm (b : ℂ), Complex.norm_exp_I_mul_ofReal, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Diagonal controls preserve the single-angle error on any pair of register wires. -/
theorem diagonal_fourier_error {n : Nat} (control target : Fin n) (d : Nat) :
    let gate (angle : ℝ) : Operator n := Matrix.diagonal fun x : Reg n =>
      if x control && x target then Complex.exp (angle * Complex.I) else 1
    ‖gate (fourierAngle d) - gate (Real.pi / (2 : ℝ)^d)‖ ≤ 2 / 1000000 := by
  dsimp only
  rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro x
  split
  · exact (phase_distance _ _).trans (fourierAngle_error d)
  · norm_num

end Qatlib.Concepts.CircuitExport
