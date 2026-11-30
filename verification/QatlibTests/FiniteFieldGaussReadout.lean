/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.FiniteFieldAlgo.GaussSums.ControlledGaussReadout
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Gauss-phase readout over the three-element field

The quadratic character over the prime field of order three is nontrivial, and
the trace Fourier kernel at frequency one is primitive. The test constructs
the actual controlled query and checks a positive phase-window guarantee.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.FiniteFieldAlgo.GaussSums
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.LocalMachine.LocalTransport

noncomputable section

namespace QatlibTests.FiniteFieldGaussReadout

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The complex quadratic character on the three-element field. -/
private def χ : MulChar (ZMod 3) ℂ := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

/-- The quadratic character on this odd prime field is nontrivial after complex embedding. -/
private theorem χ_nontrivial : χ ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr
    (quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; decide))

/-- The standard trace character on the three-element field. -/
private def ψ : AddChar (ZMod 3) ℂ := traceCharacter 3

/-- The concrete trace character is primitive. -/
private theorem ψ_primitive : ψ.IsPrimitive := trace_character_primitive 3

/-- For this character the normalized Gauss eigenvalue squares to minus one, so
the ideal experiment has a genuinely nonidentity phase. -/
theorem three_element_field_eigenvalue_squared :
    gaussEigenvalue χ ψ 1 ^ 2 = -1 := by
  have hquad : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod 3)).comp (Int.castRingHom ℂ)
  have hn : ¬ IsSquare (-1 : ZMod 3) := by
    change ¬ ∃ a : ZMod 3, -1 = a * a
    decide
  have hχ : χ (-1) = -1 := by
    change ((quadraticChar (ZMod 3) (-1) : ℤ) : ℂ) = -1
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr hn, Int.cast_neg, Int.cast_one]
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hs : (Real.sqrt (Fintype.card (ZMod 3) : ℝ) : ℂ) ^ 2 = 3 := by
    rw [hcard, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_num
  rw [gaussEigenvalue, div_pow, hs, AddChar.mulShift_one, gaussSum_sq χ_nontrivial hquad ψ_primitive,
    hχ, hcard]
  norm_num

/-- The exact controlled Gauss query on four phase labels and the three-element field. -/
private def V : Matrix (Fin 4 × (Bool × ZMod 3)) (Fin 4 × (Bool × ZMod 3)) ℂ :=
  gaussControlledQuery 4 (gaussPhaseGate χ ψ 1)

/-- The supplied controlled oracle is an actual unitary. -/
private theorem V_unitary : V ∈ Matrix.unitaryGroup (Fin 4 × (Bool × ZMod 3)) ℂ :=
  tensorGate_unitary (by simp)
    (controlOracle_unitary (gauss_phase_gate_unitary χ ψ_primitive one_ne_zero))

/-- Four-bin controlled readout over the three-element field has positive probability
of returning a label within one quarter turn of the Gauss phase. -/
theorem three_element_field_phase_window :
    0 < MeasureProb (Run V (countedPhaseCircuit 4) (gaussQPEInput 4 (by decide) χ))
      (gaussPhaseWindow (ZMod 3) 4 (gaussPhase χ ψ 1)) := by
  have h := gauss_qpe_phase_window 4 (by decide) χ χ_nontrivial ψ_primitive (β := 1)
    one_ne_zero V V_unitary 0 (by simp [V])
  simp only [mul_zero, sub_zero] at h
  exact lt_of_lt_of_le (by positivity) h

/-- Six distinct fees exercise state preparation, Fourier calls, forward and backward
discrete logs, controlled phases, and flag management on the four-label circuit. -/
theorem four_label_cost :
    gaussReadoutCost 4 ⟨2, 3, 5, 7, 11, 13⟩ = 154 := by decide

#print axioms trace_character_primitive
#print axioms character_ket_unit
#print axioms field_fourier_character
#print axioms gauss_phase_gate_unitary
#print axioms gauss_phase_gate_eigen
#print axioms field_gauss_sum_norm
#print axioms gauss_eigenvalue_norm
#print axioms gauss_uncontrolled_density
#print axioms gauss_controlled_query_factors
#print axioms gauss_controlled_query_error
#print axioms gauss_qpe_output
#print axioms gauss_qpe_phase_window
#print axioms gauss_readout_cost_eq_counted
#print axioms gauss_readout_cost_le
#print axioms three_element_field_phase_window
#print axioms three_element_field_eigenvalue_squared

end QatlibTests.FiniteFieldGaussReadout
