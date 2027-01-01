/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Padded
import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Segment

@[expose] public section

/-!
# Finite packing for the padded inputs

The extra idle data wires may participate in the circuit. Their addresses
are charged in the count in exactly the same way as all other wires.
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

variable {n m g : ℕ} {W : Type} [Fintype W]

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {k : ℕ}

private theorem address_budget (hg : g ≤ 2^(2*k)) :
    width k + 2*g ≤ 2^(2+2*k) := by
  have ha : 2*k < 2^(2*k) := Nat.lt_two_pow_self
  have hb : 2^k ≤ 2^(2*k) := (Nat.pow_le_pow_iff_right one_lt_two).mpr (by omega)
  rw [pow_add,show (2:ℕ)^2 = 4 by decide,width]
  omega

theorem padded_bound (u : Table (2*k) → Program (Padded k) (Fin (2*g)) g)
    (h : ∀ f, finiteDiamondNorm ((realize (u f)).map - paddedTarget f) ≤
      ENNReal.ofReal (accuracy (2*k))) :
    2^(2*k) ≤ (548+66*(2*k))*g := by
  by_cases hg : g ≤ 2^(2*k)
  · let c (f : Table (2*k)) (i : Fin g) := (u f i).describe (resolution (2*k) g)
    have hinj : Function.Injective c := by
      intro f f' hf
      have ha := (accuracy_pos (2*k)).le
      have h₃ := same_code (u := u f) (v := u f') (n := 2*k) (congrFun hf)
      have h₄ := diamond_triangle _ _ _ ha ha (reverse_error ha (h f)) h₃
      exact padded_separation ((diamond_triangle _ _ _ (add_nonneg ha ha) ha h₄ (h f')).trans
        (ENNReal.ofReal_le_ofReal (by linarith)))
    have hc := Fintype.card_le_of_injective _ hinj
    have he : Fintype.card (Description (Padded k) (Fin (2*g)) (resolution (2*k) g)) ≤
        2^(548 + 66*(2*k)) := by
      change Fintype.card ((Padded k ⊕ Fin (2*g)) × (Padded k ⊕ Fin (2*g)) ×
        Grid (resolution (2*k) g)) ≤ _
      rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_sum,padded_width,
        Fintype.card_fin,grid_count,← mul_assoc,← sq]
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left (address_budget hg) 2)
        (Nat.pow_le_pow_left (bin_bound hg) 32)).trans_eq ?_
      rw [← pow_mul,← pow_mul,← pow_add]
      congr 1
      ring
    rw [table_count,Fintype.card_fun,Fintype.card_fin] at hc
    have hh := hc.trans (Nat.pow_le_pow_left he g)
    rw [← pow_mul] at hh
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp hh
  · exact (le_of_not_ge hg).trans (Nat.le_mul_of_pos_left _ (by omega))

/-- For any smaller uniform budget, a single table defeats all
programs within budget on every clean work register. -/
theorem padded_budget (hg : (548+66*(2*k))*g < 2^(2*k)) :
    ∃ f : Table (2*k), ∀ (A : Type) [Fintype A] [DecidableEq A]
      (r : ℕ) (u : Program (Padded k) A r), r ≤ g →
        ¬ finiteDiamondNorm ((realize u).map - paddedTarget f) ≤
          ENNReal.ofReal (accuracy (2*k)) := by
  have he : ∃ f : Table (2*k), ∀ v : Program (Padded k) (Fin (2*g)) g,
      ¬ finiteDiamondNorm ((realize v).map - paddedTarget f) ≤
        ENNReal.ofReal (accuracy (2*k)) := by
    by_contra hf
    push Not at hf
    choose u hu using hf
    exact (not_lt_of_ge (padded_bound u hu)) hg
  obtain ⟨f,hf⟩ := he
  refine ⟨f,?_⟩
  intro A _ _ r u hr ha
  obtain ⟨v,hv⟩ := canonical u hr
  exact hf v (by rw [← hv]; exact ha)

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
