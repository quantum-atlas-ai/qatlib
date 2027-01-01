/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.IdleOutput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact simulated channel with a noncertain final indicator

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
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
set_option synthInstance.maxSize 4096

namespace Indication

/-- The identity Hamiltonian and vanishing noise have identity evolution. -/
theorem exact_flow (t : ℝ) (ht : 0 ≤ t) : scalar.flow t ht = LinearMap.id := by
  apply LinearMap.ext
  intro X
  exact stationary_of_generator_zero scalar.model X (scalar_zero X) t ht

/-- At each positive length the exactly tuned circuit implements the right channel
for every input and still gives a nonzero final probability of a negative indicator. -/
theorem separation (hn : 0 < n) :
    ∃ t : ℝ, ∃ ht : 0 ≤ t, ∃ hw : (scalarLists.rows t).weight ^ n ≤ 4,
      (1/(scalarLists.rows t).weight)^n = 1/4 ∧
      (segment scalarLists ht hw).map =
        scalarLists.spec.flow (n*t) (mul_nonneg (Nat.cast_nonneg _) ht) ∧
      ∀ X : Operator 2, IsDensityOperator X →
        1/4 < measured false t n X ∧ measured true t n X < 1 := by
  have hs : 0 < scalarLists.scale := by rw [scalar_scale]; exact one_pos
  have ht := scalarLists.duration_pos hs hn
  have hw : (scalarLists.rows (scalarLists.duration n)).weight ^ n ≤ 4 := by
    rw [scalarLists.duration_eq hs hn,Tuning.target_pow hn]
  refine ⟨_,ht.le,hw,scalarLists.quarter hs hn,?_,fun X hx => strict ht hn hw hx⟩
  rw [identity_channel ht.le hw,scalar_spec,exact_flow]

/-- A concrete equality between unconditional channels and an exact indicator probability. -/
theorem balanced :
    ∃ hw : (scalarLists.rows 1).weight ^ 1 ≤ 4,
      (segment scalarLists zero_le_one hw).map = scalar.flow 1 zero_le_one ∧
      ∀ X : Operator 2, IsDensityOperator X → measured true 1 1 X = 1/2 := by
  have hw : (scalarLists.rows 1).weight ^ 1 ≤ 4 := by
    rw [pow_one,scalar_weight zero_le_one,Tuning.denominator]
    norm_num
  exact ⟨hw,(identity_channel zero_le_one hw).trans (exact_flow _ _).symm,fun _ h => (half h).2.2⟩

end Indication

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
