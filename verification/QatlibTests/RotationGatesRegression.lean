module

import Qatlib.Concepts.UnitaryApprox.RotationGates.AnglePrecision
import Qatlib.Papers.GaussBosonic24.GateUniversal.GateModel

/-!
# Rotation word consumer checks

This ordinary module checks the signed Born column, a controlled flip on two distinct wires,
complex unitary synthesis, and a dyadic certificate with a nonzero angle discrepancy.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath (Reg Rz)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UnitaryApprox.RotationGates

/-- The shared signed rotation agrees with the Gaussian bosonic qubit rotation convention. -/
private theorem paper_ry_eq (θ : ℝ) : Qatlib.Papers.GaussBosonic24.GateUniversal.Ry θ = ry θ := by
  ext i j
  cases i <;> cases j <;> simp [Qatlib.Papers.GaussBosonic24.GateUniversal.Ry, ry_apply]

/-- The controlled lift agrees with the paper's register matrix on distinct wires. -/
example {n : ℕ} (c t : Fin n) (hct : c ≠ t) (θ : ℝ) :
    Qatlib.Papers.GaussBosonic24.GateUniversal.cryOnWires c t θ = controlledRy c t θ := by
  ext x y
  by_cases h : x c = y c
  · simp [Qatlib.Papers.GaussBosonic24.GateUniversal.cryOnWires,
      controlledRy, controlSelect, Matrix.one_apply, paper_ry_eq, h]
  · have hxy : x ≠ y := fun he => h (congrFun he c)
    simp [Qatlib.Papers.GaussBosonic24.GateUniversal.cryOnWires, controlledRy, controlSelect,
      Matrix.one_apply, paper_ry_eq, wireGate_zero_of_bit_ne hct (ry θ) h, h, hxy]

/-- At angle π/2 the corrected signed completion has equal, positive Born probabilities. -/
theorem signed_rotation_balanced :
    ‖ry (Real.pi / 2) false false‖ ^ 2 = 1 / 2 ∧ ‖ry (Real.pi / 2) true false‖ ^ 2 = 1 / 2 := by
  have h := ry_born_zero (Real.pi / 2)
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  have hs : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [hs] using h

/-- A biased velocity flip with parameter α = 1/3 has the requested nonzero Born masses. -/
example : ∃ θ : ℝ, ‖ry θ false false‖ ^ 2 = 2 / 3 ∧ ‖ry θ true false‖ ^ 2 = 1 / 3 := by
  obtain ⟨θ, h₀, h₁⟩ := exists_ry_of_flip_probability (1 / 3) (by norm_num) (by norm_num)
  exact ⟨θ, h₀.trans (by norm_num), h₁⟩

/-- The two-wire rotation word implements a flip on the active branch, with unit amplitude. -/
theorem rotation_word_controlled_flip :
    wordMatrix id (cnotRotationWord (0 : Fin 2) 1 (by decide))
      (![true, true] : Reg 2) ![true, false] = 1 := by
  rw [cnot_rotation_word_exact]
  change (if (![true, true] : Reg 2) = Function.update (![true, false] : Reg 2) 1
    ((![true, false] : Reg 2) 1 ^^ (![true, false] : Reg 2) 0) then (1 : ℂ) else 0) = 1
  rw [ite_eq_left]
  decide

/-- A complex mixing unitary on a two-qubit register has a finite rotation approximation. -/
example :
    ∃ k : ℤ, ∃ hs : List (RotationGate 2 ℤ),
      hs.length ≤ 123120 ∧
      ‖wireGate 2 0 (Rz (Real.pi / 2) * ry (Real.pi / 2)) -
          phase (dyadicAngle 20 k) • wordMatrix (dyadicAngle 20) hs‖ ≤ 1 / 8 := by
  have hU := wireGate_unitary 2 0 _
    ((Matrix.unitaryGroup Bool ℂ).mul_mem
      (Qatlib.Foundations.PureStateMath.rz_unitary (Real.pi / 2)) (ry_unitary (Real.pi / 2)))
  have h := unitary_dyadic_rotation_word 2 20 (by decide) _ hU
  norm_num at h
  obtain ⟨k, hs, hlen, herr⟩ := h
  refine ⟨k, hs, hlen, herr.trans ?_⟩
  have hlen' : (hs.length : ℝ) ≤ 123120 := by exact_mod_cast hlen
  linarith

/-- A supplied two-bit angle certificate with a nonzero discrepancy bounds the actual word. -/
example :
    dyadicAngle 2 1 ≠ 1 / 3 ∧
      ‖wordMatrix id ([.cry 0 1 (by decide) (1 / 3)] : List (RotationGate 2 ℝ)) -
      wordMatrix (dyadicAngle 2) [.cry 0 1 (by decide) 1]‖ ≤ 1 / 4 := by
  refine ⟨by norm_num [dyadicAngle], ?_⟩
  have h : GateAngleAccess 2 (.cry (0 : Fin 2) 1 (by decide) (1 / 3))
      (.cry 0 1 (by decide) 1) := ⟨1, rfl, by norm_num [RotationGate.angle, dyadicAngle, abs_of_pos]⟩
  have herr := word_angle_error (List.Forall₂.cons h List.Forall₂.nil)
  norm_num at herr
  exact herr

#print axioms exists_ry_of_flip_probability
#print axioms controlled_ry_unitary
#print axioms cnot_rotation_word_exact
#print axioms unitary_rotation_word
#print axioms word_angle_error
#print axioms unitary_dyadic_rotation_word
