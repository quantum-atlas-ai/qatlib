/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalPauli.Dictionary
public import Qatlib.Papers.LindbladSim16.MainResults.SpinPauli.Terms
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-!
# Nonnegative coefficients and allowed phases for the full local alphabet
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalLists

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Papers.LindbladSim16.MainResults.SpinPauli (Printed)
open Qatlib.Papers.LindbladSim16.MainResults.LocalPauli
  (Supported dictionary width combine represent)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

variable {D n k m p q r : ℕ} {v : Fin D ≃ Reg n}

/-- The zero coefficient also receives a legal phase. -/
theorem angle (z : ℂ) :
    ∃ θ : ℝ, θ ∈ Set.Icc 0 (2*Real.pi) ∧ coefficientPhase z = Complex.exp (θ*Complex.I) := by
  let x := coefficientPhase z
  have he : Complex.exp (x.arg*Complex.I) = x := by
    simpa only [show ‖x‖ = 1 from coefficientPhase_norm z,Complex.ofReal_one,one_mul] using
      Complex.norm_mul_exp_arg_mul_I x
  by_cases hx : 0 ≤ x.arg
  · exact ⟨x.arg,⟨hx,by linarith only [Complex.arg_le_pi x,Real.pi_pos]⟩,he.symm⟩
  · refine ⟨x.arg + 2*Real.pi,
      ⟨by linarith only [Complex.neg_pi_lt_arg x,Real.pi_pos],by linarith⟩,?_⟩
    rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,add_mul,
      Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,he]

variable (v : Fin D ≃ Reg n) (k : ℕ) (c : Fin (width n k) → ℂ)

/-- Each entry uses the magnitude of the coefficient and moves
its scalar phase onto the underlying tensor product of Paulis. -/
def terms : Terms D (width n k) :=
  ⟨fun i => (‖c i‖:ℂ),phaseAbsorbed c (dictionary v k),
    phaseAbsorbed_unitary _ _ (LocalPauli.dictionary_unitary v k)⟩

theorem printed : Printed (terms v k c) v := by
  intro i
  obtain ⟨θ,hθ,ha⟩ := angle (c i)
  let a := (Fintype.equivFin (LocalPauli.Address n k)).symm i
  refine ⟨‖c i‖,θ,norm_nonneg _,hθ,LocalPauli.letter a,rfl,?_⟩
  change coefficientPhase (c i) • LocalPauli.gate v a = _
  rw [ha,LocalPauli.gate_eq]
  rfl

theorem operator : (terms v k c).op = combine (dictionary v k) c := by
  simp only [Terms.op,terms,combine,phaseAbsorbed,smul_smul,norm_mul_coefficientPhase]

theorem cost : coefficientMass (terms v k c).coeff = coefficientMass c := by
  simp [coefficientMass,terms]

end Qatlib.Papers.LindbladSim16.MainResults.LocalLists
