/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SegmentHard
public import Qatlib.Papers.LindbladSim16.MainResults.TableSplit.Upper
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The full single-segment charge in Equation (108)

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
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Filter
variable {n m g : ℕ} {W : Type} [Fintype W] [DecidableEq W]


namespace SegmentPrice

/-- A matching ordinary gate order for this family at exactly the specified
scaled time, with no constraint on how the system is approximated. -/
theorem order (n : ℕ) :
    (∀ f : Table n, TableSplit.Within (W:=Sites n) n (whole f)) ∧
    ∃ f : Table n, ∀ (A : Type) [Fintype A] [DecidableEq A]
      (g : ℕ) (u : Program (Sites n) A g),
      finiteDiamondNorm ((realize u).map - whole f) ≤ ENNReal.ofReal (accuracy n) →
      2^n ≤ 548*(n+1)*g := by
  obtain ⟨f,_,hf⟩ := hard n
  refine ⟨fun f => TableSplit.table f positive.le,f,?_⟩
  intro A _ _ g u hu
  exact (hf A g u hu).trans (Nat.mul_le_mul_right _ (by omega))

/-- When q=1 and m=2^n, the right side of (108) is exactly printed n
at precision 1/(128m). No constant suffices even for the whole output channel. -/
theorem equation108 {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∃ f : Table n,
      duration*(input (family f)).scale = Real.log 2 ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] (g : ℕ) (u : Program (Sites n) A g),
        (g:ℝ) ≤ C*printed n →
        ¬ finiteDiamondNorm ((realize u).map - whole f) ≤ ENNReal.ofReal (accuracy n) := by
  filter_upwards [Selector.asymptotic (show 0 ≤ C*88 by positivity) 2,
    eventually_ge_atTop 1] with n hg hn
  obtain ⟨f,hs,hf⟩ := hard n
  refine ⟨f,by rw [hs,mul_one,duration],?_⟩
  intro A _ _ g u h he
  have hb : (g:ℝ) ≤ C*88*(n:ℝ)^2 := by
    rw [mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (printed_bound hn) hc)
  exact (not_lt_of_ge (hf A g u he)) ((Nat.mul_le_mul_left _ (Nat.le_floor hb)).trans_lt hg)

/-- Violation can be exhibited by a unit trace-norm operator and the same-sized
reference register as the one specified by the paper. -/
theorem witnessed {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∃ f : Table n,
      duration*(input (family f)).scale = Real.log 2 ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] (g : ℕ) (u : Program (Sites n) A g),
        (g:ℝ) ≤ C*printed n →
        ∃ X : Joint (dim (Sites n)) (dim (Sites n)), X.traceNorm = 1 ∧
          accuracy n < (tensorLeft ((realize u).map - whole f) X).traceNorm := by
  filter_upwards [equation108 hc] with n hn
  obtain ⟨f,hs,hf⟩ := hn
  exact ⟨f,hs,fun A _ _ g u h => normalized_test (accuracy_pos _).le (hf A g u h)⟩

end SegmentPrice

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
