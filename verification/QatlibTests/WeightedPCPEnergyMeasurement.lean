/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumPCPs25.MainResults.WeightedMeasurement
import Mathlib.Tactic.NormNum

set_option warningAsError true

open scoped BigOperators ComplexOrder
open Qatlib.Papers.QuantumPCPs25.MainResults.WeightedMeasurement

namespace QatlibTests.WeightedPCPEnergyMeasurement

private noncomputable def terms (i : Bool) : Matrix (Fin 2) (Fin 2) ℂ := if i then 1 else 0

example : (∀ i b, (weightedEffect (fun _ : Bool => 1 / 2) terms i b).PosSemidef) ∧
    ∑ z : Bool × Bool, weightedEffect (fun _ => 1 / 2) terms z.1 z.2 = 1 := by
  apply weighted_effects_povm
  · intro i
    norm_num
  · norm_num [Fintype.sum_bool]
  · intro i
    cases i <;> simp [terms, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
  · intro i
    cases i <;> simp [terms, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]

example :
    weightedEffect (fun _ : Bool => 1 / 2) terms true true = 0 ∧
    weightedEffect (fun _ : Bool => 1 / 2) terms false true ≠ 0 := by
  constructor
  · simp [weightedEffect, terms]
  · intro h
    have h00 := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
    norm_num [weightedEffect, terms, Matrix.smul_apply, Matrix.one_apply] at h00

private noncomputable def mixedState : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • 1

example : mixedState.PosSemidef ∧
    (∑ i : Bool, ((weightedEffect (fun _ => 1 / 2) terms i true * mixedState).trace).re) =
      1 / 2 ∧
    (((∑ i : Bool, ((1 / 2 : ℝ) : ℂ) • terms i) * mixedState).trace).re = 1 / 2 := by
  have hstate : mixedState.PosSemidef := by
    have hscalar : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    exact Matrix.PosSemidef.one.smul hscalar
  have htrace : mixedState.trace = 1 := by
    rw [mixedState, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ) * 2 = 1)
  have hweighted : (∑ i : Bool, ((1 / 2 : ℝ) : ℂ) • terms i) = mixedState := by
    simp [terms, mixedState]
  have hmul : mixedState * mixedState = ((1 / 2 : ℝ) : ℂ) • mixedState := by
    change (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * mixedState = _
    rw [smul_mul_assoc, one_mul]
  have henergy :
      (((∑ i : Bool, ((1 / 2 : ℝ) : ℂ) • terms i) * mixedState).trace).re = 1 / 2 := by
    rw [hweighted, hmul, Matrix.trace_smul, htrace]
    simp
  refine ⟨hstate, ?_, henergy⟩
  have hsum : (∑ _ : Bool, (1 / 2 : ℝ)) = 1 := by norm_num [Fintype.sum_bool]
  rw [accept_probability_eq_one_sub_energy (fun _ : Bool => 1 / 2) terms mixedState hsum
    htrace, henergy]
  norm_num

end QatlibTests.WeightedPCPEnergyMeasurement
