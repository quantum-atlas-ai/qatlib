/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalBudget

@[expose] public section

/-!
# A centred collision without stationarity of the bath

These are the literal centering and generator conditions of Eqs. (9) and
(15). Both the bath Hamiltonian and the initial qubit state may vary.
No cancellation of the mixed free-interaction terms is assumed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Centred

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Thermal (Joint share)

variable {D m : ℕ}

/-- The condition imposed in the derivation of Eq. (9). -/
def CentredAt (J : Joint D) (B : Operator 2) : Prop :=
  ∀ X : Operator D, (commutator J (X ⊗ₖ B)).traceRight = 0

/-- Free system and bath dynamics on their separate registers. -/
def free (H : Operator D) (E : Operator 2) : Joint D :=
  H ⊗ₖ (1 : Operator 2) + (1 : Operator D) ⊗ₖ E

/-- General interaction with strength `g`. -/
def joint (H : Operator D) (E : Operator 2) (J : Joint D) (g : ℝ) :=
  free H E + (g : ℂ) • J

/-- The double commutator in Eq. (15), with the prescribed environment. -/
def noise (J : Joint D) (B : Operator 2) (X : Operator D) : Operator D :=
  (-1 / 2 : ℂ) • (commutator J (commutator J (X ⊗ₖ B))).traceRight

/-- Generator of one limiting collision. -/
def generator (H : Operator D) (J : Joint D) (B : Operator 2) (X : Operator D) :=
  Thermal.drift H X + noise J B X

/-- The generator supplied in Theorem 2. -/
def Matches (G : GKSL D) (J : Fin m → Joint D) (B : Fin m → Operator 2) : Prop :=
  ∀ X, lindbladMap G X = Thermal.drift G.ham X + ∑ i, noise (J i) (B i) X

theorem hermitian {H : Operator D} {E : Operator 2} {J : Joint D}
    (hh : H.IsHermitian) (he : E.IsHermitian) (hj : J.IsHermitian) (g : ℝ) :
    (joint H E J g).IsHermitian := by
  unfold joint free Matrix.IsHermitian
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.kroneckerMap_conjTranspose, hh.eq, he.eq, hj.eq, Matrix.conjTranspose_one]
  simp

theorem first (H X : Operator D) (E : Operator 2) {J : Joint D} {B : Operator 2}
    (hc : CentredAt J B) (hb : IsDensityOperator B) (g : ℝ) :
    (commutator (joint H E J g) (X ⊗ₖ B)).traceRight = commutator H X := by
  rw [joint, Thermal.bracket_sum, Matrix.traceRight_add, Matrix.traceRight_smul, hc,
    smul_zero, add_zero]
  simp only [RIBudgets.commutator, free, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.traceRight_sub,
    Matrix.traceRight_add, Thermal.discard, Matrix.trace_mul_comm E B, hb.2, one_smul]
  abel

theorem generator_sub (H X Y : Operator D) (J : Joint D) (B : Operator 2) :
    generator H J B (X-Y) = generator H J B X - generator H J B Y := by
  have he : (X-Y) ⊗ₖ B = X ⊗ₖ B - Y ⊗ₖ B := by ext i j; simp [sub_mul]
  simp only [generator, Thermal.drift, noise, RIBudgets.commutator, he, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.traceRight_sub, smul_sub]
  abel

theorem noise_le (J : Joint D) (X : Operator D) {B : Operator 2} (hb : IsDensityOperator B) :
    (noise J B X).traceNorm ≤ 2 * ‖J‖ ^ 2 * X.traceNorm := by
  have h := (discard_le _).trans ((power_le J (X ⊗ₖ B) 2).trans
    (mul_le_mul_of_nonneg_left (append_le hb X) (by positivity)))
  rw [noise, Matrix.traceNorm_smul]
  norm_num
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem generator_le (H X : Operator D) (J : Joint D)
    {B : Operator 2} (hb : IsDensityOperator B) :
    (generator H J B X).traceNorm ≤ (2 * ‖H‖ + 2 * ‖J‖ ^ 2) * X.traceNorm := by
  rw [generator, add_mul]
  exact (Matrix.traceNorm_add_le _ _).trans (add_le_add (Thermal.drift_le H X) (noise_le J X hb))

theorem generator_sum {G : GKSL D} {J : Fin m → Joint D} {B : Fin m → Operator 2}
    (hm : 0 < m) (h : Matches G J B) (X : Operator D) :
    ∑ i, generator (share m G.ham) (J i) (B i) X = lindbladMap G X := by
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : Thermal.drift (share m G.ham) X = (m : ℂ)⁻¹ • Thermal.drift G.ham X := by
    simp only [share, Thermal.drift, RIBudgets.commutator, Matrix.smul_mul, Matrix.mul_smul,
      smul_sub, smul_smul, mul_comm]
  simp only [generator, he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, h X]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hn, one_smul]

end Qatlib.Papers.RepeatedLind23.MainResults.Centred
