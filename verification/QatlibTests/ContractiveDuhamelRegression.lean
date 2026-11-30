/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel

@[expose] public section

open Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution

/-!
# Strict consumers for the actual dissipative propagation error

The full contract is restated independently, checking non-commuting matrices,
a zero spectral gap, zero time, empty dimension, and unnormalized inputs.
The concrete matrices A=diag(1,3), B=[[1,1],[1,1]] do not commute; the
positivity of B comes from an actual Gram factor, and the positivity of A-I is
proved from the diagonal values one by one. Neither the target propagation
error nor a free normalization of the output is assumed.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section
namespace QatlibTests.ContractiveDuhamelRegression
open Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

example {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ) (t : ℝ) :
    NormedSpace.exp ((-t) • A) - NormedSpace.exp ((-t) • B) =
      ∫ s in 0..t, NormedSpace.exp ((-s) • A) * (B - A) *
        NormedSpace.exp ((-(t - s)) • B) :=
  Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.evolution_sub_eq_integral A B t

example {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ) (γ : ℝ)
    (hA : ((A - γ • (1 : Matrix I I ℂ)) +
      (A - γ • (1 : Matrix I I ℂ))ᴴ).PosSemidef)
    (hB : (B + Bᴴ).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((-t) • A) - NormedSpace.exp ((-t) • B)‖ ≤
      (if γ = 0 then t else (1 - Real.exp (-γ * t)) / γ) * ‖A - B‖ :=
  Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.norm_evolution_sub_le_damping A B γ hA hB ht

example {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ)
    (hA : (A + Aᴴ).PosSemidef) (hB : (B + Bᴴ).PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((-t) • A) - NormedSpace.exp ((-t) • B)‖ ≤ t * ‖A - B‖ :=
  Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.norm_evolution_sub_le A B hA hB ht

private def A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 3]
private def C : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0]
private def B : Matrix (Fin 2) (Fin 2) ℂ := Cᴴ * C

/-- The exact `A_gap` invariant under the original hypotheses and resource conventions. -/
private theorem A_gap : (A - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
  have he : A - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (![0, 2] : Fin 2 → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.diagonal]
  rw [he, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- The exact `B_psd` invariant under the original hypotheses and resource conventions. -/
private theorem B_psd : B.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self C

-- Reject the commutative shortcut: the off-diagonal products differ.
example : A * B ≠ B * A := by
  intro he
  have h := congrArg (fun M => M (0 : Fin 2) (1 : Fin 2)) he
  norm_num [A, B, C, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h

example {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((-t) • A) - NormedSpace.exp ((-t) • B)‖ ≤
      (1 - Real.exp (-t)) * ‖A - B‖ := by
  simpa [Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.damping, Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.evolution] using Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.norm_evolution_sub_le_of_posSemidef A B 1 A_gap B_psd ht

example {t : ℝ} (ht : 0 ≤ t) (v : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    ‖Qatlib.Foundations.PureStateMath.BornBridge.toEuclidean_fromVec (NormedSpace.exp ((-t) • A) *ᵥ v -
        NormedSpace.exp ((-t) • B) *ᵥ v)‖ ≤
      ((1 - Real.exp (-t)) * ‖A - B‖) * ‖Qatlib.Foundations.PureStateMath.BornBridge.toEuclidean_fromVec v‖ := by
  simpa [Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.damping, Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.evolution] using Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.norm_evolution_mulVec_sub_le A B 1 A_gap B_psd ht v

-- Zero time is exact, regardless of positivity, normalization, or dimension.
example {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ) :
    Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.evolution A 0 - Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.evolution B 0 = 0 := by simp

example (t : ℝ) : Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.damping 0 t = t := by simp [Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.damping]
example (γ : ℝ) : Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.damping γ 0 = 0 := by
  by_cases h : γ = 0 <;> simp [Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.damping, h]

-- The public theorem does not introduce a nonempty-dimension requirement.
example {t : ℝ} (ht : 0 ≤ t) :
    ‖Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.evolution (0 : Matrix (Fin 0) (Fin 0) ℂ) t - Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.evolution 0 t‖ ≤
      t * ‖(0 : Matrix (Fin 0) (Fin 0) ℂ) - 0‖ :=
  Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.norm_evolution_sub_le 0 0 (by simpa using (Matrix.PosSemidef.zero (n := Fin 0) (R := ℂ)))
    (by simpa using (Matrix.PosSemidef.zero (n := Fin 0) (R := ℂ))) ht

-- A negative spectral floor is allowed, but is not mislabeled a contraction.
example {I : Type} [Fintype I] [DecidableEq I] (t : ℝ) :
    Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.evolution ((-1 : ℝ) • (1 : Matrix I I ℂ)) t =
      Real.exp t • (1 : Matrix I I ℂ) := by
  simpa [Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.evolution] using Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.evolution_scalar_shift (0 : Matrix I I ℂ) (-1) t

end QatlibTests.ContractiveDuhamelRegression
