/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.PartialTraceCovariance
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.NoncommRing

/-!
# The matrix minimal conditional expectation

The normalization in equation (13) uses the actual positive square
root of the reference state and the inverse positive square root of
its marginal. The partial trace commutes with operators on the retained
system, giving equation (14), unitality, and consistency.

## References

* [KastoryanoBrandao2014]
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

namespace Qatlib.Papers.CommGibbsSamp14

variable {D E : ℕ}

/-- The observable obtained by the reduced normalization in equation (14)
and its embedding back into the full matrix algebra. -/
noncomputable def minimalExpectation
    (ρ X : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) :
    Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ :=
  let S := CFC.sqrt ρ
  let T := (CFC.sqrt (PartialTrace ρ))⁻¹
  TensorGate (T * PartialTrace (S * X * S.conjTranspose) * T.conjTranspose) (1 : Operator E)

/-- Moving the inverse square root through the partial trace identifies the
implementation with the one-sandwich form of equation (13). -/
theorem minimalExpectation_eq_source
    (ρ X : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) :
    let η := TensorGate ((CFC.sqrt (PartialTrace ρ))⁻¹) (1 : Operator E) * CFC.sqrt ρ
    minimalExpectation ρ X = TensorGate (PartialTrace (η * X * η.conjTranspose)) (1 : Operator E) := by
  let T := (CFC.sqrt (PartialTrace ρ))⁻¹
  let S := CFC.sqrt ρ
  change TensorGate (T * PartialTrace (S * X * S.conjTranspose) * T.conjTranspose) (1 : Operator E) =
    TensorGate (PartialTrace ((TensorGate T (1 : Operator E) * S) * X *
      (TensorGate T (1 : Operator E) * S).conjTranspose)) (1 : Operator E)
  rw [← partialTrace_tensorLeft_sandwich]
  congr 2
  rw [Matrix.conjTranspose_mul]
  noncomm_ring

private theorem partialTrace_posDef [NeZero E]
    {ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ} (hρ : ρ.PosDef) :
    (PartialTrace ρ).PosDef := by
  have hdecomp : PartialTrace ρ = ∑ a : Fin E, ρ.submatrix (fun i => (i, a)) (fun i => (i, a)) := by
    ext i j
    simp [PartialTrace, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [hdecomp]
  have hnonempty : (Finset.univ : Finset (Fin E)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne E)⟩, Finset.mem_univ _⟩
  apply Matrix.posDef_sum hnonempty
  intro a _
  exact hρ.submatrix (fun _ _ h => congrArg Prod.fst h)

private theorem inverseSqrt_normalizes {m : Operator D} (hm : m.PosDef) :
    let T := (CFC.sqrt m)⁻¹
    T * m * T.conjTranspose = 1 ∧ T.conjTranspose * m * T = 1 := by
  let B := CFC.sqrt m
  let T := B⁻¹
  have hBs : B.conjTranspose = B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg m)).isHermitian
  have hTs : T.conjTranspose = T := by
    change (B⁻¹).conjTranspose = B⁻¹
    rw [Matrix.conjTranspose_nonsing_inv, hBs]
  obtain ⟨hB, hsq⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_isUnit_sqrt_and_eq_sqrt_mul_sqrt.mp hm.isStrictlyPositive
  have hdet : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB
  have h : T * m * T = 1 := by
    calc
      _ = (T * B) * (B * T) := by
        rw [hsq]
        change T * (B * B) * T = _
        noncomm_ring
      _ = 1 := by
        change (B⁻¹ * B) * (B * B⁻¹) = 1
        rw [B.nonsing_inv_mul hdet, B.mul_nonsing_inv hdet, one_mul]
  change T * m * T.conjTranspose = 1 ∧ T.conjTranspose * m * T = 1
  rw [hTs]
  exact ⟨h, h⟩

/-- The minimal conditional expectation preserves positive semidefiniteness. -/
theorem minimalExpectation_positive
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    {X : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ} (hX : X.PosSemidef) :
    (minimalExpectation ρ X).PosSemidef := by
  let S := CFC.sqrt ρ
  let T := (CFC.sqrt (PartialTrace ρ))⁻¹
  change ((T * PartialTrace (S * X * S.conjTranspose) * T.conjTranspose) ⊗ₖ (1 : Operator E)).PosSemidef
  have hY := (partialTrace_posSemidef (hX.mul_mul_conjTranspose_same S)).mul_mul_conjTranspose_same T
  exact hY.kronecker Matrix.PosSemidef.one

/-- A full-rank state on a nonempty erased subsystem yields the unital
map in equation (15). -/
theorem minimalExpectation_unital [NeZero E]
    {ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ} (hρ : ρ.PosDef) :
    minimalExpectation ρ 1 = 1 := by
  let S := CFC.sqrt ρ
  let T := (CFC.sqrt (PartialTrace ρ))⁻¹
  have hS : S.conjTranspose = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hsquare : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  change TensorGate (T * PartialTrace (S * 1 * S.conjTranspose) * T.conjTranspose) (1 : Operator E) = 1
  rw [Matrix.mul_one, hS, hsquare, (inverseSqrt_normalizes (partialTrace_posDef hρ)).1]
  change (1 : Operator D) ⊗ₖ (1 : Operator E) = 1
  exact Matrix.one_kronecker_one

/-- The minimal conditional expectation preserves the expectation in its
reference state, as asserted by equation (16). -/
theorem minimalExpectation_consistent [NeZero E]
    {ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ} (hρ : ρ.PosDef)
    (X : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) :
    (ρ * minimalExpectation ρ X).trace = (ρ * X).trace := by
  let S := CFC.sqrt ρ
  let T := (CFC.sqrt (PartialTrace ρ))⁻¹
  let Y := PartialTrace (S * X * S.conjTranspose)
  have hS : S.conjTranspose = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hsquare : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  change (ρ * TensorGate (T * Y * T.conjTranspose) (1 : Operator E)).trace = _
  rw [← trace_partialTrace, partialTrace_tensorLeft_mul]
  calc
    _ = (T.conjTranspose * (PartialTrace ρ * T * Y)).trace := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = ((T.conjTranspose * PartialTrace ρ * T) * Y).trace := by
      congr 1
      noncomm_ring
    _ = Y.trace := by rw [(inverseSqrt_normalizes (partialTrace_posDef hρ)).2, Matrix.one_mul]
    _ = (ρ * X).trace := by
      dsimp only [Y]
      rw [trace_partialTrace, hS, Matrix.trace_mul_comm (S * X) S, ← Matrix.mul_assoc, hsquare]

end Qatlib.Papers.CommGibbsSamp14
