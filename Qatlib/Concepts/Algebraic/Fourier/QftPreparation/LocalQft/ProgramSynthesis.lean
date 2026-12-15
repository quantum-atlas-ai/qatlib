/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.Fourier.QftPreparation.LocalQft.PhasePreservingSynthesis
public import Qatlib.Foundations.Circuit.Synthesis.GateSynthesis.LocalQFTSynth.CleanWordComposition

/-!
# Phase-preserving synthesis of a local QFT program

Compose the certified single-gate words in the order required by the local program
semantics. The total operator error and final dirty-sector leakage meet the requested
dyadic tolerance while the compiled program uses a single shared auxiliary bit.
-/

@[expose] public section

namespace Qatlib.Concepts.QftPreparation.LocalQft

open Matrix
open Qatlib.Concepts.MatrixAccess.RitzPipeline (tolerance)
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
  (LocalQFTGate localGateMatrix localGateMatrix_unitary localProgramMatrix localProgramMatrix_cons)
open Qatlib.Foundations.GateSynthesis.LocalQFTSynth
open scoped Matrix.Norms.L2Operator

/-- Concatenation of emitted letters follows matrix product order. -/
theorem eval_word_append {w : ℕ} (a b : List (PaddedLetter w)) :
    evalWord (a ++ b) = evalWord a * evalWord b := by
  simp only [evalWord, List.map_append, List.prod_append]

/-- Every local QFT program admits a phase-preserving compiled word of fixed templates.
The fourth-power cost is summed over the individual encodings, each at precision
raised by at most the ceiling binary logarithm of the program length. -/
theorem exists_phase_preserving_program :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {w : ℕ} (gates : List (LocalQFTGate w)) (k : ℕ), 1 ≤ k →
      let p := k + Nat.clog 2 gates.length
      ∃ word : List (PaddedLetter w),
        word.length ≤ C * (gates.map (fun g => ((gateBits g).length + p) ^ 4)).sum ∧
        oracleCalls word = 0 ∧
        ‖evalWord word * insertAux 0 - insertAux 0 * localProgramMatrix gates‖ ≤ tolerance k ∧
        ‖(insertAux 1)ᴴ * (evalWord word * insertAux 0)‖ ≤ tolerance k := by
  obtain ⟨C, hC, synth⟩ := exists_phase_preserving_word
  refine ⟨C, hC, ?_⟩
  intro w gates k hk
  dsimp only
  have combine (p : ℕ) (hp : 1 ≤ p) (source : List (LocalQFTGate w)) :
      ∃ word : List (PaddedLetter w),
        word.length ≤ C * (source.map (fun g => ((gateBits g).length + p) ^ 4)).sum ∧
        ‖evalWord word * insertAux 0 - insertAux 0 * localProgramMatrix source‖
          ≤ (source.length : ℝ) * tolerance p := by
    induction source with
    | nil =>
      exact ⟨[], by simp, by simp [evalWord, localProgramMatrix]⟩
    | cons g gs ih =>
      obtain ⟨first, _, hfirstLength, _, hfirstError, _⟩ := synth g p hp
      obtain ⟨later, hlaterLength, hlaterError⟩ := ih
      refine ⟨later ++ first, ?_, ?_⟩
      · simp only [List.length_append, List.map_cons, List.sum_cons, Nat.mul_add]
        omega
      · rw [eval_word_append, localProgramMatrix_cons]
        refine (clean_action_compose_le (evalWord_mem_unitary later)
          (localGateMatrix_unitary g) hlaterError hfirstError).trans_eq ?_
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
  obtain ⟨word, hlength, herror⟩ := combine (k + Nat.clog 2 gates.length) (by omega) gates
  have hclean := herror.trans (length_mul_dyadic_tolerance_le gates.length k)
  exact ⟨word, hlength, rfl, hclean, leakage_le_of_clean_error _ _ hclean⟩

end Qatlib.Concepts.QftPreparation.LocalQft
