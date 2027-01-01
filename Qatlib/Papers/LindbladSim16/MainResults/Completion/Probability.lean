/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Canonical

@[expose] public section

/-!
# The required column magnitudes are explicit label probabilities

The conditional row law uses coefficient magnitudes normalized by the
row mass. A zero-mass row uses the prescribed bypass basis state. The
purifier probabilities use the squares of row masses.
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


/-- Conditional address distribution, including the zero-mass convention. -/
def indicatorProb (R : Rows D J A) (z : A) (j : J) (x : J × A) :=
  if x.1 = j then
    if 0 < R.mass j then ‖R.coeff j x.2‖/R.mass j
    else if x.2 = z then (1:ℝ) else 0
  else 0

/-- Purifier distribution with all indicator bits blank. -/
def purifierProb (R : Rows D J A) (z : A) (x : J × A) :=
  if x.2 = z then R.mass x.1 ^ 2/R.weight else 0

omit [Fintype J] in
theorem indicator_probability (R : Rows D J A) (z : A) (j : J) (x : J × A) :
    ‖referenceB R z x (j,z)‖^2 = indicatorProb R z j x := by
  rcases x with ⟨k,a⟩
  by_cases h : k=j
  · subst k
    by_cases hm : 0 < R.mass j
    · simp only [referenceB,select,Matrix.of_apply,ite_true,Native.prep,ite_eq_left hm,
        coefficientPrepare,indicatorProb]
      rw [nonnegativePrepare_column _ _ (fun _ => Real.sqrt_nonneg _),
        Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sq_sqrt (div_nonneg (norm_nonneg (R.coeff j a)) (R.mass_nonneg j))
    · by_cases h : a=z <;> simp [referenceB,select,Native.prep,hm,indicatorProb,h]
  · simp [referenceB,select,h,indicatorProb]

theorem purifier_probability (R : Rows D J A) (j₀ : J) (z : A) (x : J × A) :
    ‖referenceP R j₀ x (j₀,z)‖ ^ 2 = purifierProb R z x := by
  rw [referenceP,Matrix.kronecker_apply,nonnegativePrepare_column _ _ R.mu_nonneg]
  by_cases h : x.2=z
  · rw [Matrix.one_apply,ite_eq_left h,mul_one,Complex.norm_of_nonneg (R.mu_nonneg _),
      Rows.mu,div_pow,R.root_sq,purifierProb,ite_eq_left h]
  · simp [h,purifierProb]

/-- The unitary completion and the choice of phases are free after
meeting these two families of real-valued probability checks. -/
theorem matches_iff :
    Matches R j₀ z B P ↔
    B ∈ Matrix.unitaryGroup _ ℂ ∧ P ∈ Matrix.unitaryGroup _ ℂ ∧
    (∀ j x, ‖B x (j,z)‖^2 = indicatorProb R z j x) ∧
    (∀ x, ‖P x (j₀,z)‖^2 = purifierProb R z x) := by
  simp only [Matches,IndicatorLaw,PurifierLaw,←indicator_probability,
    ←purifier_probability R j₀,sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rfl

end Qatlib.Papers.LindbladSim16.MainResults.Completion
