/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QHamDescent23.MainResults.AnalogMeasurement
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hamming-encoded descent consumer checks

Two registers with two qubits each exercise the product embedding and both
Hamiltonian terms. A nonconstant diagonal potential gives explicit
Schrödinger solutions at a time-rescaling factor of two.
-/

open scoped Matrix BigOperators
open Matrix Qatlib.Papers.QHamDescent23
open Qatlib.Papers.QHamDescent23.MainResults.HammingEncoding

set_option autoImplicit false
set_option warningAsError true
noncomputable section

/-- A quadratic cross term on the two mesh coordinates. -/
private def potential (j : Mesh 2 2) : ℝ :=
  ((j 0).val : ℝ) / 2 * ((j 1).val : ℝ) / 2

/-- The exact phase evolution of an amplitude under a real diagonal energy. -/
private def phase (E t : ℝ) : ℂ := Complex.exp ((-Complex.I * (E : ℂ)) * (t : ℂ))

/-- The phase derivative is the energy multiplied by the phase and by minus i. -/
private theorem hasDerivAt_phase (E t : ℝ) :
    HasDerivAt (phase E) ((-Complex.I * (E : ℂ)) * phase E t) t := by
  unfold phase
  have hc := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (E : ℂ))
  simpa [mul_comm] using hc.cexp

/-- The mesh solution from the binomial initial state. -/
private def meshState (t : ℝ) (j : Mesh 2 2) : ℂ :=
  phase (potential j) t * binomialAmplitudes 2 2 j

/-- The simulator solution has the doubled energy of the decoded configuration. -/
private def registerState (s : ℝ) (b : Registers 2 2) : ℂ :=
  phase (2 * potential (decode b)) s * ∏ i, uniformState 2 (b i)

example : (hammingEncoding 2 2)ᴴ * hammingEncoding 2 2 = 1 :=
  hamming_encoding_adjoint_mul 2 2

example : ‖WithLp.toLp 2 (hammingEncoding 2 2 *ᵥ binomialAmplitudes 2 2)‖ =
    ‖WithLp.toLp 2 (binomialAmplitudes 2 2)‖ :=
  norm_hamming_encoding_mulVec _

example : onRegister (0 : Fin 2) (aPrime 2) * hammingEncoding 2 2 =
    hammingEncoding 2 2 * onRegister (0 : Fin 2) (meshLadder 2) :=
  hamming_transverse_intertwines _

example :
    diagonal ((fun j => (potential j : ℂ)) ∘ decode) * hammingEncoding 2 2 =
      hammingEncoding 2 2 * diagonal (fun j => (potential j : ℂ)) :=
  hamming_diagonal_intertwines _

example :
    (∑ b : Registers 2 2,
      if decode b 0 = 1 then Complex.normSq (registerState (3 / 2) b) else 0) =
        ∑ j : Mesh 2 2, if j 0 = 1 then Complex.normSq (meshState 3 j) else 0 := by
  refine decoded_probability_at_rescaled_time potential (fun _ => 0) (fun _ => 1)
    2 (by norm_num) meshState registerState ?_ ?_ ?_ ?_ 3 (fun j => j 0 = 1)
  · intro t
    simp only [registerHamiltonian, Complex.ofReal_zero, zero_smul, Complex.ofReal_one,
      one_smul, zero_add]
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    exact funext fun _ => Complex.conj_ofReal _
  · intro t
    rw [hasDerivAt_pi]
    intro j
    simpa [meshState, meshHamiltonian, mulVec_diagonal, mul_assoc] using
      (hasDerivAt_phase (potential j) t).mul_const (binomialAmplitudes 2 2 j)
  · intro s
    rw [hasDerivAt_pi]
    intro b
    simpa [registerState, registerHamiltonian, smul_mulVec, mulVec_diagonal, mul_assoc,
      mul_left_comm, mul_comm] using
      (hasDerivAt_phase (2 * potential (decode b)) s).mul_const
        (∏ i : Fin 2, uniformState 2 (b i))
  · have hm : meshState 0 = binomialAmplitudes 2 2 := by
      funext j
      simp [meshState, phase]
    have hr : registerState 0 = (fun b => ∏ i, uniformState 2 (b i)) := by
      funext b
      simp [registerState, phase]
    rw [hm, hr]
    exact (hamming_encoding_binomial 2 2).symm

#print axioms hamming_encoding_adjoint_mul
#print axioms norm_hamming_encoding_mulVec
#print axioms hamming_encoding_binomial
#print axioms hamming_diagonal_intertwines
#print axioms hamming_transverse_intertwines
#print axioms decoded_probability_at_rescaled_time
