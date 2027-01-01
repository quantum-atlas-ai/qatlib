/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Selector.Packing

@[expose] public section

/-!
# Failure of the multiplexed-U cost on page 20

For any fixed address convention, one data qubit and width-one Pauli
lists already require more than logarithmically many local gates. The
result permits a constant implementation error and unlimited clean work.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Selector

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Filter

/-- No fixed polynomial in the address width suffices for all jump
selectors, even on the single active indicator slice. -/
theorem polynomial_obstruction {C : ℝ} (hc : 0 ≤ C) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ e : Code n, ∃ f : Table n,
      ∀ (A : Type) [Fintype A] [DecidableEq A] (g : ℕ) (u : Program (Sites n) A g),
        (g:ℝ) ≤ C*(n:ℝ)^d →
        ¬finiteDiamondNorm ((realize u).map - action e f) ≤ ENNReal.ofReal (1/4) := by
  filter_upwards [asymptotic hc d] with n hn
  intro e
  have hw : Fintype.card (Sites n) ≤ 2^n := by
    rw [Fintype.card_option,Fintype.card_fin]
    exact Nat.lt_two_pow_self
  obtain ⟨f,hf⟩ := unavailable (W := Sites n)
    (P := fun f U => finiteDiamondNorm (U - action e f) ≤ ENNReal.ofReal (1/4))
    hw hn (separated e)
  exact ⟨f,fun A _ _ g u hg => hf A g u (Nat.le_floor hg)⟩

/-- The disputed cost is q(log(mq)+N) with q=N=1 and m=2ⁿ. A circuit
on the n address bits and one system bit fails at full error 1/4. -/
theorem multiplexor_false {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ e : Code n, ∃ f : Table n,
      (input (signs f)).scale = 1 ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] (g : ℕ) (u : Program (Sites n) A g),
        (g:ℝ) ≤ C*(Real.log ((2:ℝ)^n)+1) →
        ∃ X : Joint (dim (Sites n)) (dim (Sites n)), X.traceNorm = 1 ∧ 1/4 <
          (tensorLeft ((realize u).map - action e f) X).traceNorm := by
  filter_upwards [polynomial_obstruction (show 0 ≤ 2*C by positivity) 1,
    eventually_ge_atTop 1] with n hn hp
  intro e
  obtain ⟨f,hf⟩ := hn e
  refine ⟨f,input_scale _ (by positivity),?_⟩
  intro A _ _ g u hg
  apply normalized_test (by norm_num)
  refine hf A g u (hg.trans ?_)
  rw [pow_one,Real.log_pow]
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hp
  have hb : (n:ℝ)*Real.log 2 + 1 ≤ 2*n := by
    linarith only [ha,mul_le_mul_of_nonneg_left
      (show Real.log 2 ≤ 1 by linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) n)]
  linarith only [mul_le_mul_of_nonneg_left hb hc]

end Qatlib.Papers.LindbladSim16.MainResults.Selector
