/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Budget
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Order

@[expose] public section

/-!
# Obstruction to the uniform gate count of Theorem 1

The cost model permits all one- and two-qubit unitaries and arbitrary
finite clean workspaces with final discard. Lookup of an arbitrary
classical table is not an additional free primitive in this model.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.GateBound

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

variable {n k : ℕ}

open Filter

theorem hard_table {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∃ f : Table n, ¬ Fits f ⌊C * (88*(n:ℝ)^2)⌋₊ := by
  filter_upwards [eventually_ge_atTop 1,polynomial (614*88*C) 3] with n hn hg
  by_contra! hf
  let k := ⌊C * (88*(n:ℝ)^2)⌋₊
  have hb : (2:ℝ)^n ≤ (548 + 66*(n:ℝ)) * k := by
    have hp : 2^n ≤ (548+66*n)*k := table_lower hf
    exact_mod_cast hp
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 548 + 66*(n:ℝ) ≤ 614*n := by linarith
  have hk : (k:ℝ) ≤ C * (88*(n:ℝ)^2) := Nat.floor_le (by positivity)
  exact (not_lt_of_ge ((hb.trans (mul_le_mul ha hk (Nat.cast_nonneg k)
    (by positivity))).trans_eq (show (614:ℝ)*n*(C*(88*(n:ℝ)^2)) =
      614*88*C*(n:ℝ)^3 by ring))) hg

/-- For each claimed constant, every sufficiently large width has an
input with q=1, normalized time one and m=2ⁿ, that violates Eq. (8).
The work dimension, local gate parameters, lengths and addresses can
all depend arbitrarily on the input. -/
theorem equation8_false {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∃ f : Table n, (input (family f)).scale = 1 ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] (g : ℕ) (u : Program (Sites n) A g),
        (g : ℝ) ≤ C * printed n →
        ¬ finiteDiamondNorm ((realize u).map - target f) ≤ ENNReal.ofReal (accuracy n) := by
  filter_upwards [hard_table hc,eventually_ge_atTop 1] with n h hn
  obtain ⟨f,hf⟩ := h
  refine ⟨f,family_scale _,?_⟩
  intro A _ _ g u hg he
  have hk := Nat.le_floor (hg.trans (mul_le_mul_of_nonneg_left (printed_bound hn) hc))
  obtain ⟨v,hv⟩ := canonical u hk
  apply hf
  exact ⟨_,_,le_rfl,v,by rw [← hv]; exact he⟩

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
