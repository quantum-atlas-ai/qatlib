/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Selector.Probe

@[expose] public section

/-!
# Local-gate counting for coherent address tables

A common success condition can be tested on any fixed data wires. The
work wires and continuous gate parameters may depend on the table.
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

/-- A packing bound using only the separation required by the output
test. Up to 2ⁿ data wires are permitted. -/
theorem code_bound {P : Table n → Module.End ℂ (Operator (dim W)) → Prop}
    (hw : Fintype.card W ≤ 2^n) (u : Table n → Program W (Fin (2*g)) g)
    (hu : ∀ f, P f (realize (u f)).map)
    (hsep : ∀ f f' U V, P f U → P f' V →
      finiteDiamondNorm (U-V) ≤ ENNReal.ofReal (accuracy n) → f = f') :
    2^n ≤ (548+66*n)*g := by
  by_cases hg : g ≤ 2^n
  · let c (f : Table n) (i : Fin g) := (u f i).describe (resolution n g)
    have hinj : Function.Injective c := fun f f' he =>
      hsep f f' _ _ (hu f) (hu f') (same_code (congrFun he))
    have hc := Fintype.card_le_of_injective _ hinj
    have ha : Fintype.card W+2*g ≤ 2^(2+n) := by
      rw [pow_add,show (2:ℕ)^2 = 4 by decide]
      omega
    have he : Fintype.card (Description W (Fin (2*g)) (resolution n g)) ≤
        2^(548+66*n) := by
      change Fintype.card ((W ⊕ Fin (2*g)) × (W ⊕ Fin (2*g)) × Grid (resolution n g)) ≤ _
      rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
        grid_count,←mul_assoc,←sq]
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left ha 2)
        (Nat.pow_le_pow_left (bin_bound hg) 32)).trans_eq ?_
      rw [←pow_mul,←pow_mul,←pow_add]
      congr 1
      ring
    rw [table_count,Fintype.card_fun,Fintype.card_fin] at hc
    have hh := hc.trans (Nat.pow_le_pow_left he g)
    rw [←pow_mul] at hh
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp hh
  · exact (le_of_not_ge hg).trans (Nat.le_mul_of_pos_left _ (by omega))

/-- Whenever the count fails, one table defeats all programs, with
any finite number of work wires and all smaller gate counts allowed. -/
theorem unavailable {P : Table n → Module.End ℂ (Operator (dim W)) → Prop}
    (hw : Fintype.card W ≤ 2^n) (hg : (548+66*n)*g < 2^n)
    (hsep : ∀ f f' U V, P f U → P f' V →
      finiteDiamondNorm (U-V) ≤ ENNReal.ofReal (accuracy n) → f = f') :
    ∃ f, ∀ (A : Type) [Fintype A] [DecidableEq A] (l : ℕ) (u : Program W A l),
      l ≤ g → ¬P f (realize u).map := by
  have hm : ∃ f, ∀ u : Program W (Fin (2*g)) g, ¬P f (realize u).map := by
    by_contra! h
    choose u hu using h
    exact (not_lt_of_ge (code_bound hw u hu hsep)) hg
  obtain ⟨f,hf⟩ := hm
  refine ⟨f,?_⟩
  intro A _ _ l u hl
  obtain ⟨v,hv⟩ := canonical u hl
  rw [hv]
  exact hf v

/-- The gate ceiling may be any fixed polynomial in the address width. -/
theorem asymptotic {C : ℝ} (hc : 0 ≤ C) (d : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, (548+66*n)*⌊C*(n:ℝ)^d⌋₊ < 2^n := by
  filter_upwards [Filter.eventually_ge_atTop 1,polynomial (614*C) (d+1)] with n hn hg
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 548 + 66*(n:ℝ) ≤ 614*n := by linarith
  have hk : (⌊C*(n:ℝ)^d⌋₊:ℝ) ≤ C*(n:ℝ)^d := Nat.floor_le (by positivity)
  have hu := (mul_le_mul ha hk (Nat.cast_nonneg _) (by positivity)).trans_lt
    (lt_of_eq_of_lt (by rw [pow_succ]; ring) hg)
  exact_mod_cast hu

end Qatlib.Papers.LindbladSim16.MainResults.Selector
