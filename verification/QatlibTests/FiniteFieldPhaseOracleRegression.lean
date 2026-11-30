/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.CharacterSums.FiniteFieldPhaseOracle
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CharacterSums.FiniteFieldPhaseOracle

namespace QatlibTests.FiniteFieldPhaseOracleRegression

private abbrev F := ZMod 3

private noncomputable def ψ : AddChar F ℂ := AddChar.FiniteField.primitiveChar_to_Complex F

private theorem ψ_primitive : ψ.IsPrimitive :=
  AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F

private def χ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

private theorem χ_ne_one : χ ≠ 1 := by
  have hchar : ringChar F ≠ 2 := by
    change ringChar (ZMod 3) ≠ 2
    norm_num [ZMod.ringChar_zmod_n]
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hchar
  intro h
  have he := DFunLike.congr_fun h (u : F)
  norm_num [χ, hu, MulChar.one_apply_coe] at he

example : trace ((additiveOracle ψ 0)ᴴ * additiveOracle ψ 1) = 0 := by
  rw [additive_trace_orthogonality ψ_primitive]
  simp

example : trace ((multiplicativeOracle (1 : MulChar F ℂ))ᴴ * multiplicativeOracle χ) = 0 := by
  simp [multiplicative_trace_orthogonality, χ_ne_one]

example : diagonal (fun x : F => χ x) ∉ Matrix.unitaryGroup F ℂ :=
  raw_multiplicative_diagonal_not_unitary χ

example :
    Complex.normSq (Inner uniformUnitState (ApplyGate (mixedOracle χ ψ) uniformUnitState)) =
      3 / 4 := by
  rw [uniform_unit_return_probability χ_ne_one ψ_primitive]
  norm_num [F, ZMod.card, Fintype.card_units]

end QatlibTests.FiniteFieldPhaseOracleRegression
