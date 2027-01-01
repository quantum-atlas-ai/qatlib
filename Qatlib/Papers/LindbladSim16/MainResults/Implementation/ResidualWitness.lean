/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResidualTest
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ScalarAmplified
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Testing the two residual vectors on the actual LCU input

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
variable {U P : Matrix H H ℂ} {V Y Z : Matrix H I ℂ} {c : ℝ} {n : ℕ}
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Indication

/-- Any pair solving both equations has fixed, unequal squared lengths and a nonzero overlap. -/
def ForcedLengths (U : Matrix H H ℂ) (V Z : Matrix H I ℂ) (x : QState I) : Prop :=
  ∀ b w : QState H,
    U *ᵥ (V *ᵥ x) = (1/2:ℂ) • (Z *ᵥ x) + (root/2) • b →
    U *ᵥ w = (root/2) • (Z *ᵥ x) - (1/2:ℂ) • b →
    Inner (Z *ᵥ x) (Z *ᵥ x) = 2 ∧ Inner b b = 2/3 ∧ Inner w w = 5/3 ∧
      root * Inner (V *ᵥ x) w = 1 ∧ ¬ Normalized b ∧ ¬ Normalized w

/-- At Gram factor two, no freedom in the unspecified vectors can restore normalization. -/
theorem forced (h : Prepared U V Z P)
    (hg : Zᴴ * Z = (2:ℂ) • (1 : Matrix I I ℂ)) {x : QState I} (hx : Normalized x) :
    ForcedLengths U V Z x := by
  intro b w hb hw
  obtain ⟨rfl,rfl⟩ := unique_vectors h x b w hb hw
  obtain ⟨hz,hb',hw',ho⟩ := lengths h hg hx
  refine ⟨hz,hb',hw',ho,?_,?_⟩
  · rw [normalized_iff_inner_self,hb']
    norm_num
  · rw [normalized_iff_inner_self,hw']
    norm_num

/-- The one-step scalar example has parameter exactly one quarter. Its two residuals
cannot be interpreted as normalized state vectors, on any pure input. -/
theorem residual_witness {x : QState (Fin 2)} (hx : Normalized x) :
    let R := scalarLists.rows 1
    let z := zeroLabel 1 1
    1/R.weight = 1/4 ∧ ForcedLengths (batch R none z 1)
      (encodingFiber (I := Fin 2) (initial none z 1)) (columns (ideal R z 1)) x := by
  have hw : (scalarLists.rows 1).weight = 4 := by
    rw [scalar_weight zero_le_one,Tuning.denominator]
    norm_num
  have hu : (scalarLists.rows 1).weight^1 ≤ 4 := by rw [hw,pow_one]
  have hg := ideal_scalar zero_le_one 1
  rw [show (((1+(1:ℝ)^2)^1:ℝ):ℂ) = 2 by norm_num] at hg
  exact ⟨by rw [hw],forced (scalar_prepared zero_le_one hu) hg hx⟩

end Indication

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
