/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalModel

@[expose] public section

/-!
# Parity cancellation for the qubit bath

Conjugation by the bath `Z` preserves the partial trace, fixes the free
Hamiltonian and the initial tensor, and negates the interaction. This
proves the cancellations used after Eq. (19), including both mixed orders.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli

variable {D : ℕ}

private def twist (Y : Joint D) : Joint D :=
  ((1 : Operator D) ⊗ₖ pauliZ) * Y * ((1 : Operator D) ⊗ₖ pauliZ)

private theorem twist_trace (Y : Joint D) : (twist Y).traceRight = Y.traceRight := by
  have he : (1 : Operator D) ⊗ₖ pauliZ =
      Matrix.diagonal (fun j : Fin D × Fin 2 => if j.2 = 0 then (1 : ℂ) else -1) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    fin_cases a <;> fin_cases b <;> by_cases h : i = j <;>
      simp [pauliZ, h]
  rw [twist, he]
  ext i j
  simp [Matrix.traceRight, Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.sum_univ_two]

private theorem twist_mul (A B : Joint D) : twist (A * B) = twist A * twist B := by
  let Z := (1 : Operator D) ⊗ₖ pauliZ
  have hz : Z * Z = 1 := by
    unfold Z
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, pauliZ_sq, Matrix.one_kronecker_one]
  change Z * (A * B) * Z = Z * A * Z * (Z * B * Z)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Z Z,
    hz, Matrix.mul_one]

private theorem twist_bracket (A B : Joint D) :
    twist (commutator A B) = commutator (twist A) (twist B) := by
  rw [RIBudgets.commutator, RIBudgets.commutator, ← twist_mul, ← twist_mul]
  unfold twist
  rw [Matrix.mul_sub, Matrix.sub_mul]

private theorem twist_initial (X : Operator D) (p : ℝ) :
    twist (X ⊗ₖ state p) = X ⊗ₖ state p := by
  have hz : pauliZ * state p = state p * pauliZ := by
    simpa [energy] using stationary 1 p
  rw [twist, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, hz, Matrix.mul_assoc, pauliZ_sq, Matrix.mul_one]

private theorem twist_free (H : Operator D) (ω : ℝ) :
    twist (free H ω) = free H ω := by
  unfold twist free energy
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, pauliZ_sq]

private theorem twist_interaction (V : Operator D) :
    twist (interaction V) = -interaction V := by
  have hl : pauliZ * lower * pauliZ = -lower := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliZ, lower, Matrix.mul_apply, Fin.sum_univ_two]
  have hh : pauliZ * lowerᴴ * pauliZ = -lowerᴴ := by
    have he := congrArg Matrix.conjTranspose hl
    simpa [Matrix.mul_assoc] using he
  unfold twist interaction
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, hl, hh]
  ext i j
  simp [add_comm]

private theorem odd_zero {Y : Joint D} (h : twist Y = -Y) : Y.traceRight = 0 := by
  have e := twist_trace Y
  rw [h, Matrix.traceRight_neg] at e
  calc
    Y.traceRight = (1 / 2 : ℂ) • (Y.traceRight - -Y.traceRight) := by module
    _ = 0 := by rw [e, sub_self, smul_zero]

/-- All odd powers, including the first and third orders in Eq. (19). -/
theorem odd_power (V X : Operator D) (p : ℝ) (n : ℕ) (hn : Odd n) :
    ((commutator (interaction V))^[n] (X ⊗ₖ state p)).traceRight = 0 := by
  have he (k : ℕ) : twist ((commutator (interaction V))^[k] (X ⊗ₖ state p)) =
      (-1 : ℂ) ^ k • (commutator (interaction V))^[k] (X ⊗ₖ state p) := by
    induction k with
    | zero => simp [twist_initial]
    | succ k ih =>
      rw [Function.iterate_succ_apply', twist_bracket, twist_interaction, ih, pow_succ']
      simp only [RIBudgets.commutator, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul,
        Matrix.mul_smul, mul_smul, neg_one_smul, smul_sub, neg_sub_neg, smul_neg]
  exact odd_zero (by simpa only [hn.neg_one_pow, neg_one_smul] using he n)

/-- Both orders vanish. A first-order centering condition does not supply this identity. -/
theorem mixed (H V X : Operator D) (ω p : ℝ) :
    (commutator (free H ω) (commutator (interaction V) (X ⊗ₖ state p))).traceRight = 0 ∧
    (commutator (interaction V) (commutator (free H ω) (X ⊗ₖ state p))).traceRight = 0 := by
  constructor <;> apply odd_zero <;>
    rw [twist_bracket, twist_bracket, twist_initial, twist_free, twist_interaction] <;>
    simp only [RIBudgets.commutator, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.neg_mul] <;> abel

end Qatlib.Papers.RepeatedLind23.MainResults.Thermal
