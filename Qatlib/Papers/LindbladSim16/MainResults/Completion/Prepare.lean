/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Trace

@[expose] public section

/-!
# The only constrained columns of the auxiliary preparations

Each preparation is unitary on the logical control space. Only the
magnitudes of the indicated columns are prescribed. No condition on
relative phases or on other columns is imposed beyond unitarity.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Completion

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

variable {N : ℕ} {I J K : Type}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Concepts.Execution.WorkspaceCP

open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.Encoding

variable {r : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Addressed
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles pair Realized)

variable {A : Type} {u v : ℕ}


variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
variable {R : Rows D J A} {j₀ : J} {z : A}
variable {B P : Matrix (J × A) (J × A) ℂ}


/-- Conditional distribution on the joint output register for an
initial indicator z, at every row separately. -/
def IndicatorLaw (R : Rows D J A) (z : A) (B : Matrix (J × A) (J × A) ℂ) :=
  ∀ j x, ‖B x (j,z)‖ = ‖select (Native.prep R z) x (j,z)‖

/-- Purifier distribution from a single blank input. -/
def PurifierLaw (R : Rows D J A) (j₀ : J) (z : A) (P : Matrix (J × A) (J × A) ℂ) :=
  ∀ x, ‖P x (j₀,z)‖ = ‖(nonnegativePrepare R.mu j₀ ⊗ₖ (1 : Matrix A A ℂ)) x (j₀,z)‖

omit [Fintype J] in
theorem IndicatorLaw.off (h : IndicatorLaw R z B) {x : J × A} {j : J} (hx : x.1 ≠ j) :
    B x (j,z) = 0 := by
  apply norm_eq_zero.mp
  rw [h]
  simp [select,hx]

theorem PurifierLaw.off (h : PurifierLaw R j₀ z P) {x : J × A} (hx : x.2 ≠ z) :
    P x (j₀,z) = 0 := by
  apply norm_eq_zero.mp
  rw [h,Matrix.kronecker_apply,Matrix.one_apply_ne hx,mul_zero,norm_zero]

/-- Joint amplitude at an arbitrary label, before the data operation. -/
theorem joint (hb : IndicatorLaw R z B) (hp : PurifierLaw R j₀ z P)
    (x : J × A) : (B * P) x (j₀,z) = B x (x.1,z) * P (x.1,z) (j₀,z) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (x.1,z)]
  · intro y _ hy
    by_cases ha : y.2 = z
    · rcases y with ⟨j,a⟩
      change a = z at ha
      subst a
      have h : x.1 ≠ j := fun h => hy (Prod.ext h.symm rfl)
      rw [hb.off h,zero_mul]
    · rw [hp.off ha,mul_zero]
  · simp

theorem same_mass {s t : ℂ} (h : ‖s‖ = ‖t‖) : star s * s = star t * t := by
  rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,←Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,h]

/-- The unconstrained completions can change a scalar phase but not the
density of any single selected branch. -/
theorem phase_free {s t : ℂ} (h : ‖s‖ = ‖t‖) (M X : Operator D) :
    (s • M) * X * (s • M)ᴴ = (t • M) * X * (t • M)ᴴ := by
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,same_mass h]

end Qatlib.Papers.LindbladSim16.MainResults.Completion
