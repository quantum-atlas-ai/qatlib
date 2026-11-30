/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.QftPreparation.LocalQft.ProgramSynthesis

open Matrix
open Qatlib.Concepts.MatrixAccess.RitzPipeline (tolerance)
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum (LocalQFTGate localProgramMatrix)
open Qatlib.Concepts.QftPreparation.LocalQft
open Qatlib.Foundations.GateSynthesis.LocalQFTSynth
open scoped Matrix.Norms.L2Operator

-- A Hadamard followed by a signed phase with coincident controls exercises shared cleanup.
example {w : ℕ} (a : Fin w) (e k : ℕ) (hk : 1 ≤ k) :
    let source : List (LocalQFTGate w) := [.h a, .cp a a e true]
    ∃ word : List (PaddedLetter w), oracleCalls word = 0 ∧
      ‖evalWord word * insertAux 0 - insertAux 0 * localProgramMatrix source‖ ≤ tolerance k ∧
      ‖(insertAux 1)ᴴ * (evalWord word * insertAux 0)‖ ≤ tolerance k := by
  obtain ⟨_, _, synth⟩ := exists_phase_preserving_program
  obtain ⟨word, _, hquery, hclean, hleak⟩ := synth [.h a, .cp a a e true] k hk
  exact ⟨word, hquery, hclean, hleak⟩
