/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.BathGibbs
public import Qatlib.Concepts.Circuit.Synthesis.UnitaryApprox.RotationGates.SignedRotations

@[expose] public section

/-!
# A rotation and a CNOT for the purification in Eqs. (30)–(33)

The output is the actual first column of the two-qubit gate product,
with Boolean labels relabelled as zero and one. The last register is
discarded. Both endpoint probabilities are included.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Preparation

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.QuantumGibbs.SamplingCost
open Qatlib.Concepts.UnitaryApprox.RotationGates

/-- Angle of the first column before the half-angle convention of `ry`. -/
def angle (p : ℝ) := Real.arccos (Real.sqrt p)

theorem angle_bounds (p : ℝ) : 0 ≤ angle p ∧ angle p ≤ Real.pi / 2 :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)⟩

theorem cos_angle {p : ℝ} (hp : p ≤ 1) : Real.cos (angle p) = Real.sqrt p :=
  Real.cos_arccos (by linarith [Real.sqrt_nonneg p]) (Real.sqrt_le_one.mpr hp)

theorem sin_angle {p : ℝ} (hp : 0 ≤ p) : Real.sin (angle p) = Real.sqrt (1-p) := by
  rw [angle, Real.sin_arccos, Real.sq_sqrt hp]

/-- The first bit controls the CNOT. The second bit starts in zero. -/
def gate (a : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  CNOT * (ry (2*a) ⊗ₖ (1 : Matrix Bool Bool ℂ))

theorem gate_unitary (a : ℝ) : gate a ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  refine mul_mem cnot_unitary ?_
  have h := ry_unitary (2*a)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h ⊢
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    h, Matrix.one_mul, Matrix.one_kronecker_one]

/-- State from the zero-zero column in the same basis as the public Gibbs purification. -/
def output (a : ℝ) : QState (Fin 2 × Fin 2) := fun i =>
  gate a (boolEquivFin2.symm i.1, boolEquivFin2.symm i.2) (false,false)

theorem output_formula (a : ℝ) (i : Fin 2 × Fin 2) :
    output a i = if i = (0,0) then (Real.cos a : ℂ)
      else if i = (1,1) then (Real.sin a : ℂ) else 0 := by
  have h : 2*a/2 = a := by ring
  obtain ⟨i,j⟩ := i
  fin_cases i <;> fin_cases j <;>
    simp [output, gate, boolEquivFin2, CNOT, permMatrix, cnotFlip, Matrix.mul_apply,
      Fintype.sum_prod_type, ry_apply, h]

theorem purified (β : ℝ) :
    output (angle (ground β)) = purifiedGibbsTwoLevel β := by
  funext i
  rw [output_formula, cos_angle (ground_range β).2.le, sin_angle (ground_range β).1.le,
    excited]
  rfl

/-- The exact partial trace after any imperfect angle. -/
theorem marginal (a : ℝ) :
    (pureDensity (output a)).traceRight = state (Real.cos a ^ 2) := by
  have ha : (Real.sin a : ℂ) ^ 2 = 1 - (Real.cos a : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow,
      show Real.sin a ^ 2 = 1 - Real.cos a ^ 2 by linarith [Real.sin_sq_add_cos_sq a]]
    push_cast
    rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pureDensity, Matrix.traceRight, Matrix.vecMulVec, Fin.sum_univ_two, output_formula,
      state, -Complex.ofReal_cos, -Complex.ofReal_sin, ← sq, ha]

theorem prepare {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (pureDensity (output (angle p))).traceRight = state p := by
  rw [marginal, cos_angle hp', Real.sq_sqrt hp]

theorem exact_gibbs (β : ℝ) :
    (pureDensity (output (angle (ground β)))).traceRight = gibbsDensity (lowerᴴ * lower) β := by
  rw [prepare (ground_range β).1.le (ground_range β).2.le, gibbs_number]

end Qatlib.Papers.RepeatedLind23.MainResults.Preparation
