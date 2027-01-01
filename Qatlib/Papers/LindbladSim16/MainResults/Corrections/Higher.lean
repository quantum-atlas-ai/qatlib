/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Product
import Mathlib.Tactic.Module

@[expose] public section

/-!
# The missing products in the accumulated trace defect

A unit scalar Hamiltonian and zero jump have Pauli size one. The
Euler Gram matrix is scalar and saturates the geometric bound at every
length, even though the exact channel is the identity.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Corrections

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler

/-- A width-one instance with a unit coefficient for the identity. -/
def scalar : Spec 2 1 := ⟨1,Matrix.isHermitian_one,fun _ => 0⟩

theorem scalar_size : scalar.size = 1 := by
  simp [scalar,Spec.size]

theorem scalar_drift : scalar.drift = (-Complex.I) • (1 : Operator 2) := by
  simp [scalar,Spec.drift,gram]

theorem scalar_zero (X : Operator 2) : scalar.generator X = 0 := by
  rw [Spec.generator_apply,scalar_drift,gain_apply]
  simp [scalar]

theorem scalar_gram {t : ℝ} (ht : 0 ≤ t) :
    ∑ j, (scalar.kraus t j)ᴴ * scalar.kraus t j =
      ((1 : ℂ) + (t : ℂ)^2) • (1 : Operator 2) := by
  have he : scalar.driftᴴ * scalar.drift = 1 := by
    rw [scalar_drift]
    simp [smul_smul]
  rw [Spec.step_gram _ ht,he,add_smul,one_smul]

/-- The k-fold defect is exactly the geometric upper bound. -/
theorem scalar_defect {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ‖errorGram (scalar.kraus t) k‖ = (1+t^2)^k-1 := by
  have he : ∑ a : Fin k → Option (Fin 1),
      (word (scalar.kraus t) a)ᴴ * word (scalar.kraus t) a =
      ((1 : ℂ)+(t : ℂ)^2)^k • (1 : Operator 2) := by
    induction k with
    | zero =>
      rw [Fintype.sum_unique,word]
      simp
    | succ k ih =>
      rw [word_gram,ih]
      simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,← Finset.smul_sum]
      rw [scalar_gram ht,smul_smul,pow_succ ((1 : ℂ)+(t : ℂ)^2) k]
  have hn : 0 ≤ (1+t^2)^k-1 :=
    sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg t)))
  have hc : ((1 : ℂ)+(t : ℂ)^2)^k • (1 : Operator 2) - 1 =
      (((1+t^2)^k-1 : ℝ) : ℂ) • (1 : Operator 2) := by
    push_cast
    rw [sub_smul,one_smul]
  rw [errorGram,he,hc,norm_smul,Complex.norm_of_nonneg hn,l2_norm_one_eq,mul_one]

/-- Eq. (79) fails already at two repetitions, for every positive step. -/
theorem equation79_false {t : ℝ} (ht : 0 < t) :
    2*(t*scalar.size)^2 < ‖errorGram (scalar.kraus t) 2‖ := by
  rw [scalar_defect ht.le,scalar_size]
  linarith only [show 0 < t^4 by positivity]

end Qatlib.Papers.LindbladSim16.MainResults.Corrections
