/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Star.Norm

@[expose] public section

/-!
# A reset stage with the two ordered exponential operations of Figure 1

Each invocation starts with a fresh m+1 dimensional environment. The
joint exponential runs for the square root of the step time, followed
by the system-only exponential for the step time and a partial trace.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Star

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D m : ℕ} {t : ℝ}

open Qatlib.Concepts.TrotterFormula.GeneralOrder

variable (S : Spec D m)

/-- Star-coupling gate before discarding the environment. -/
def interaction (t : ℝ) := NormedSpace.exp (exponent (arrow S) (Real.sqrt t))

/-- Independent system evolution. -/
def energy (t : ℝ) := NormedSpace.exp (exponent S.ham t)

/-- Apply a system gate with the environment still present. -/
def system (m : ℕ) (M : Operator D) : Matrix (Space D m) (Space D m) ℂ :=
  (1 : Matrix (Env m) (Env m) ℂ) ⊗ₖ M

theorem system_seed (M : Operator D) :
    system m M * seed D m = seed D m * M := by
  ext ⟨a,i⟩ j
  rw [system,Matrix.mul_apply,Fintype.sum_prod_type]
  cases a <;> simp [seed,columns,Matrix.one_apply,Matrix.mul_apply]

theorem system_sub (M N : Operator D) : system m (M-N) = system m M - system m N := by
  ext i j
  simp [system,mul_sub]

theorem system_one (D m : ℕ) : system m (1 : Operator D) = 1 := by
  rw [system,Matrix.one_kronecker_one]

theorem system_bound (m : ℕ) (M : Operator D) : ‖system m M‖ ≤ ‖M‖ := by
  rw [system,l2_norm_kronecker]
  exact mul_le_of_le_one_left (norm_nonneg _) l2_norm_one_le

/-- The chronological product prior to the partial trace. -/
def joint (t : ℝ) := system m (energy S t) * interaction S t

theorem joint_unitary (t : ℝ) : joint S t ∈ Matrix.unitaryGroup _ ℂ := by
  have hi : interaction S t ∈ Matrix.unitaryGroup _ ℂ := by
    simpa only [interaction,one_smul] using general_trotter_exp_unitary _ 1
      (exponent_skew (hermitian S) (Real.sqrt t))
  have he : energy S t ∈ Matrix.unitaryGroup _ ℂ := by
    simpa only [energy,one_smul] using general_trotter_exp_unitary _ 1 (exponent_skew S.hermitian t)
  exact mul_mem (Matrix.kronecker_mem_unitary (one_mem _) he) hi

/-- Stinespring column of one initialized collision. -/
def actual (t : ℝ) := joint S t * seed D m

theorem iso (t : ℝ) : IsIsometry (actual S t) := by
  have he : (joint S t)ᴴ * joint S t = 1 := (joint_unitary S t).1
  rw [IsIsometry,actual,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ←Matrix.mul_assoc (joint S t)ᴴ,he,Matrix.one_mul]
  exact seed_iso D m

/-- The physical channel of one reset step. -/
def channel (t : ℝ) : QuantumChannel D D := reduced (actual S t) (iso S t)

theorem seeded (m : ℕ) (X : Operator D) :
    seed D m * X * (seed D m)ᴴ =
    (Matrix.single none none 1 : Matrix (Env m) (Env m) ℂ) ⊗ₖ X := by
  ext ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b <;> simp [seed,columns,Matrix.mul_apply,Matrix.one_apply]

/-- Exact state transition, including initialization and discarding. -/
theorem channel_apply (t : ℝ) (X : Operator D) :
    (channel S t).map X =
      (joint S t * ((Matrix.single none none 1 : Matrix (Env m) (Env m) ℂ) ⊗ₖ X) *
        (joint S t)ᴴ).traceLeft := by
  change discard (actual S t) X = _
  rw [discard_apply,actual,←seeded,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Qatlib.Papers.LindbladSim16.MainResults.Star
