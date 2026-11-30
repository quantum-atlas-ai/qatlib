/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.QftPreparation.LocalQft.PhasePreservingSynthesis

/-!
# Local Fourier synthesis consumer tests

Check the uniform synthesis theorem on a controlled phase outside the small primitive
exponents. An independent basis-entry check distinguishes the active and inactive branches.
-/

open Matrix
open Qatlib.Foundations.GateSynthesis.LocalQFTSynth
open Qatlib.Concepts.QftPreparation.LocalQft
open Qatlib.Concepts.MatrixAccess.RitzPipeline (tolerance)
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum (localGateMatrix dyadicPhaseAngle)
open Qatlib.Foundations.PureStateMath (Reg)
open scoped Matrix.Norms.L2Operator

set_option warningAsError true
set_option autoImplicit false

/-- The two-wire phase request has a nonempty binary description. -/
example : gateBits (.cp (0 : Fin 2) 1 6 false) ≠ [] := by decide

/-- A fixed controlled Hadamard remains unitary with two distinct controls. -/
example : letterMatrix (PaddedLetter.controlled (0 : Fin 2) 1 0) ∈
    Matrix.unitaryGroup (Padded 2) ℂ :=
  letterMatrix_mem_unitary _

/-- On two distinct wires, exponent six can be compiled at precision twelve while
controlling the error and the dirty sector of a single auxiliary qubit. -/
example : ∃ (C : ℕ) (word : List (PaddedLetter 2)),
    oracleCalls word = 0 ∧
    word.length ≤ C * ((gateBits (.cp (0 : Fin 2) 1 6 false)).length + 12) ^ 4 ∧
    ‖evalWord word * insertAux 0 -
      insertAux 0 * localGateMatrix (.cp 0 1 6 false)‖ ≤ tolerance 12 ∧
    ‖(insertAux 1)ᴴ * (evalWord word * insertAux 0)‖ ≤ tolerance 12 := by
  obtain ⟨C, _, h⟩ := exists_phase_preserving_word
  obtain ⟨word, hq, hlen, _, herr, hdirty⟩ := h (.cp (0 : Fin 2) 1 6 false) 12 (by decide)
  exact ⟨C, word, hq, hlen, herr, hdirty⟩

/-- Distinct controls distinguish the all-ones input from the all-zero input at
the quarter-turn phase. -/
example :
    let U := onControls (0 : Fin 2) 1 (phaseBlock (dyadicPhaseAngle 2 false)) * insertAux 0
    U (0, fun _ => true) (fun _ => true) = Complex.I ∧
    U (0, fun _ => false) (fun _ => false) = 1 := by
  dsimp only
  rw [onControls_dyadic_phase_clean]
  have h (x : Reg 2) : ((insertAux (w := 2) 0 * localGateMatrix (.cp (0 : Fin 2) 1 2 false)) :
      Matrix (Padded 2) (Reg 2) ℂ) (0, x) x =
      localGateMatrix (.cp (0 : Fin 2) 1 2 false) x x := by
    classical
    change ((insertAux (w := 2) 0 * diagonal _) : Matrix (Padded 2) (Reg 2) ℂ) (0, x) x =
      (diagonal _ : Matrix (Reg 2) (Reg 2) ℂ) x x
    simp [insertAux]
  constructor
  · rw [h]
    have hphase : Complex.exp (dyadicPhaseAngle 2 false * Complex.I) = Complex.I := by
      rw [show dyadicPhaseAngle 2 false = Real.pi / 2 by norm_num [dyadicPhaseAngle]; ring]
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.exp_pi_div_two_mul_I
    simp [hphase]
  · rw [h]
    simp

/-- Both auxiliary sectors appear in the physical output space and are orthogonal. -/
example : (insertAux (w := 2) 1)ᴴ * insertAux (w := 2) 0 =
    (0 : Matrix (Reg 2) (Reg 2) ℂ) := by
  rw [insertAux_adjoint_mul, ite_eq_right (by decide)]

#print axioms Qatlib.Concepts.QftPreparation.LocalQft.exists_phase_preserving_word
#print axioms Qatlib.Concepts.QftPreparation.LocalQft.evalWord_mem_unitary
#print axioms Qatlib.Concepts.QftPreparation.LocalQft.reindex_insertAux_zero
