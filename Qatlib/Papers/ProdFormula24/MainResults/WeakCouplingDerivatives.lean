/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NoncommRing

/-!
# Leading local error of the two-term THRIFT formula

[BosseEtAl2024Thrift], Theorem 1 and equations (7)–(9), in
[arXiv:2403.08729v3](https://arxiv.org/abs/2403.08729v3).
The two-term word agrees with the target through its first derivative
at zero. In the second derivative, the free generator cancels and the
remaining error is the commutator of the two weak generators, scaled
by the square of the coupling. These identities concern the expansion
at zero time.
-/

@[expose] public section

noncomputable section

open NormedSpace

namespace Qatlib.Papers.ProdFormula24

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The product of three constant-generator evolutions. -/
def threeFactor (X Y Z : A) (t : ℝ) : A :=
  exp (t • X) * exp (t • Y) * exp (t • Z)

/-- The first derivative of the three-factor word as a function of time. -/
private theorem deriv_threeFactor (X Y Z : A) (t : ℝ) :
    deriv (threeFactor X Y Z) t =
      ((X * exp (t • X)) * exp (t • Y) + exp (t • X) * (Y * exp (t • Y))) *
        exp (t • Z) + (exp (t • X) * exp (t • Y)) * (Z * exp (t • Z)) := by
  change deriv (fun u : ℝ => exp (u • X) * exp (u • Y) * exp (u • Z)) t = _
  simpa only [Pi.mul_def] using
    (((hasDerivAt_exp_smul_const' X t).mul (hasDerivAt_exp_smul_const' Y t)).mul
      (hasDerivAt_exp_smul_const' Z t)).deriv

/-- The second derivative of the three-factor word minus the corresponding
exact exponential is the sum of ordered pair commutators. -/
private theorem deriv2_threeFactor_sub_exact (X Y Z : A) :
    deriv (deriv (threeFactor X Y Z)) 0 -
      deriv (deriv (fun t : ℝ => exp (t • (X + Y + Z)))) 0 =
    (X * Y - Y * X) + (X * Z - Z * X) + (Y * Z - Z * Y) := by
  have hWord := funext (deriv_threeFactor X Y Z)
  have hExact : deriv (fun t : ℝ => exp (t • (X + Y + Z))) =
      fun t => (X + Y + Z) * exp (t • (X + Y + Z)) :=
    funext fun t => (hasDerivAt_exp_smul_const' (X + Y + Z) t).deriv
  rw [hWord, hExact]
  have hx := hasDerivAt_exp_smul_const' X (0 : ℝ)
  have hy := hasDerivAt_exp_smul_const' Y (0 : ℝ)
  have hz := hasDerivAt_exp_smul_const' Z (0 : ℝ)
  have hPair := HasDerivAt.add ((hx.const_mul X).mul hy) (hx.mul (hy.const_mul Y))
  have h := HasDerivAt.add (hPair.mul hz) ((hx.mul hy).mul (hz.const_mul Z))
  simp only [Pi.mul_def, Pi.add_def] at h
  rw [h.deriv, ((hasDerivAt_exp_smul_const' (X + Y + Z) (0 : ℝ)).const_mul _).deriv]
  simp only [zero_smul, exp_zero, mul_one, one_mul]
  noncomm_ring

/-- The two-term THRIFT formula with free generator `X` and weak generators
`Y` and `Z`. Physical Hamiltonians can absorb `-i` into the generators. -/
def thriftPair (X Y Z : A) (α : ℝ) : ℝ → A :=
  threeFactor (X + α • Y) (-X) (X + α • Z)

/-- The THRIFT word and the target have the same value and the same first
derivative at zero. -/
theorem thrift_pair_value_and_deriv (X Y Z : A) (α : ℝ) :
    thriftPair X Y Z α 0 = 1 ∧
    deriv (thriftPair X Y Z α) 0 = X + α • Y + α • Z := by
  constructor
  · simp [thriftPair, threeFactor]
  · rw [thriftPair, deriv_threeFactor]
    simp only [zero_smul, exp_zero, mul_one, one_mul]
    abel

/-- The difference between the second time derivatives of the two-term
THRIFT word and the target at zero is exactly the coupling squared times
the commutator of the two weak generators. -/
theorem thrift_pair_deriv2_sub_exact (X Y Z : A) (α : ℝ) :
    deriv (deriv (thriftPair X Y Z α)) 0 -
      deriv (deriv (fun t : ℝ => exp (t • (X + α • Y + α • Z)))) 0 =
    α ^ 2 • (Y * Z - Z * Y) := by
  have hSum : (X + α • Y) + (-X) + (X + α • Z) = X + α • Y + α • Z := by abel
  rw [thriftPair, ← hSum, deriv2_threeFactor_sub_exact]
  have hComm :
      ((X + α • Y) * (-X) - (-X) * (X + α • Y)) +
        ((X + α • Y) * (X + α • Z) - (X + α • Z) * (X + α • Y)) +
        ((-X) * (X + α • Z) - (X + α • Z) * (-X)) =
      (α • Y) * (α • Z) - (α • Z) * (α • Y) := by
    generalize α • Y = U
    generalize α • Z = V
    noncomm_ring
  rw [hComm]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, pow_two]

end Qatlib.Papers.ProdFormula24
