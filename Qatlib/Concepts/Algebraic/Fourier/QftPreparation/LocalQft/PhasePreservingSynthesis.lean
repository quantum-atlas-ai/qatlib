/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Synthesis.GateSynthesis.LocalQFTSynth.ControlledCliffordT
public import Qatlib.Foundations.Circuit.Synthesis.GateSynthesis.LocalQFTSynth.DyadicPrecision
public import Qatlib.Concepts.Linear.Access.MatrixAccess.RitzPipeline.FixedGateSynthesisDefs
public import Qatlib.Concepts.Information.States.UnbiasedBases.ThreeBasis.SolovayKitaevCount

/-!
# Phase-preserving synthesis for local Fourier gates

The Public SU(2) Solovay–Kitaev theorem supplies words for the auxiliary phase block.
The clean-sector transport preserves the original signed phase, including on superpositions
of active and inactive control values. The result bounds quantum resources and approximate
ancilla restoration, with word existence supplied by the upstream approximation theorem.
-/

@[expose] public section

namespace Qatlib.Concepts.QftPreparation.LocalQft

open Matrix
open Qatlib.Foundations.GateSynthesis.LocalQFTSynth
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum (LocalQFTGate localGateMatrix
  dyadicPhaseAngle localGateMatrix_unitary)
open Qatlib.Concepts.MatrixAccess.RitzPipeline (cleanEmbed opcodeOf tolerance)
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec (wordBits)
open Qatlib.Concepts.UnbiasedBases.ThreeBasis (su2Set)
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2
open Qatlib.Foundations.PureStateMath (Reg)
open scoped Matrix.Norms.L2Operator

/-- The canonical binary encoding of a width and a single local QFT instruction. -/
def gateBits {w : ℕ} (g : LocalQFTGate w) : List Bool := wordBits ⟨w, [opcodeOf g]⟩

/-- Interpret the fixed local letter templates with Public Hadamard, swap, and Clifford–T
matrices. -/
noncomputable def letterMatrix {w : ℕ} : PaddedLetter w → Matrix (Padded w) (Padded w) ℂ
  | .hadamard a => onData (localGateMatrix (.h a))
  | .swap a c => onData (localGateMatrix (.swap a c))
  | .controlled a c i => onControls a c (ctGen i)

/-- Evaluate a word in matrix product order, with its rightmost letter acting first. -/
noncomputable def evalWord {w : ℕ} (word : List (PaddedLetter w)) :
    Matrix (Padded w) (Padded w) ℂ := (word.map letterMatrix).prod

/-- Each fixed template acts unitarily on the padded register. -/
theorem letterMatrix_mem_unitary {w : ℕ} (g : PaddedLetter w) :
    letterMatrix g ∈ unitary (Matrix (Padded w) (Padded w) ℂ) := by
  cases g with
  | hadamard a => exact onData_mem_unitary (localGateMatrix_unitary (.h a))
  | swap a c => exact onData_mem_unitary (localGateMatrix_unitary (.swap a c))
  | controlled a c i => exact onControls_mem_unitary a c (ctGen_mem_unitary i)

/-- The physical operator of an emitted word is unitary. -/
theorem evalWord_mem_unitary {w : ℕ} (word : List (PaddedLetter w)) :
    evalWord word ∈ unitary (Matrix (Padded w) (Padded w) ℂ) := by
  induction word with
  | nil => exact one_mem _
  | cons g gs ih => exact mul_mem (letterMatrix_mem_unitary g) ih

/-- Evaluating the controlled letters of a word gives the controlled Clifford–T evaluation
of that word. -/
theorem evalWord_controlled {w : ℕ} (a c : Fin w) (u : List (Fin 3)) :
    evalWord (u.map (PaddedLetter.controlled a c)) = onControls a c (ctEval u) := by
  induction u with
  | nil => simp [evalWord, ctEval, onControls_one]
  | cons i u ih =>
      change onControls a c (ctGen i) * evalWord (u.map (PaddedLetter.controlled a c)) =
        onControls a c (ctGen i * ctEval u)
      rw [ih, onControls_mul]

/-- The clean sector in product coordinates is the Public zero-suffix embedding after
reindexing its rows. -/
theorem reindex_insertAux_zero (w : ℕ) :
    Matrix.reindex (paddedRegEquiv w) (Equiv.refl (Reg w)) (insertAux 0) =
      cleanEmbed w (w + 1) := by
  classical
  ext p z
  have hz : paddedRegEquiv w (0, z) =
      (fun i : Fin (w + 1) => if h : i.val < w then z ⟨i.val, h⟩ else false) := by
    funext i
    change Fin.snoc (α := fun _ : Fin (w + 1) => Bool) z false i = _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.is_lt]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    insertAux, cleanEmbed, ← hz, Equiv.symm_apply_eq]

/-- The controlled auxiliary phase block restricts to the Public signed dyadic gate on
clean inputs. -/
theorem onControls_dyadic_phase_clean {w : ℕ} (a c : Fin w) (e : ℕ) (neg : Bool) :
    onControls a c (phaseBlock (dyadicPhaseAngle e neg)) * insertAux 0 =
      insertAux 0 * localGateMatrix (.cp a c e neg) :=
  onControls_phaseBlock_clean a c (dyadicPhaseAngle e neg)

/-- Each canonically encoded local Fourier gate and positive precision admit a word
over the fixed templates with phase-sensitive clean-input error at most `2⁻ᵏ`.
The word uses one auxiliary qubit and zero oracle calls. Dirty-sector leakage has the
same bound. One natural constant bounds both the gate and auxiliary counts by a
quartic in the sum of the encoded gate length and precision. -/
theorem exists_phase_preserving_word :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ {w : ℕ} (g : LocalQFTGate w) (k : ℕ), 1 ≤ k →
        ∃ word : List (PaddedLetter w),
          oracleCalls word = 0 ∧
          word.length ≤ C * ((gateBits g).length + k) ^ 4 ∧
          1 ≤ C * ((gateBits g).length + k) ^ 4 ∧
          ‖evalWord word * insertAux 0 - insertAux 0 * localGateMatrix g‖ ≤ tolerance k ∧
          ‖(insertAux 1)ᴴ * (evalWord word * insertAux 0)‖ ≤ tolerance k := by
  obtain ⟨C, hC, hSK⟩ := exists_word_dyadic_of_polylog ctEval su2Set
    skExponent_pos.le skExponent_lt_four.le exists_word_approx_polylog
  refine ⟨C, hC, ?_⟩
  intro w g k hk
  have hsize : k ^ 4 ≤ ((gateBits g).length + k) ^ 4 := Nat.pow_le_pow_left (by omega) _
  have hbound : 1 ≤ C * ((gateBits g).length + k) ^ 4 :=
    Nat.mul_pos (by omega) (pow_pos (by omega) _)
  suffices ∃ word : List (PaddedLetter w),
      word.length ≤ C * ((gateBits g).length + k) ^ 4 ∧
      ‖evalWord word * insertAux 0 - insertAux 0 * localGateMatrix g‖ ≤ tolerance k by
    obtain ⟨word, hlen, herr⟩ := this
    exact ⟨word, rfl, hlen, hbound, herr, leakage_le_of_clean_error _ _ herr⟩
  have htol : 0 ≤ tolerance k := by unfold tolerance; positivity
  cases g with
  | h a =>
      refine ⟨[.hadamard a], hbound, ?_⟩
      simpa [evalWord, letterMatrix, onData_mul_insertAux] using htol
  | swap a c =>
      refine ⟨[.swap a c], hbound, ?_⟩
      simpa [evalWord, letterMatrix, onData_mul_insertAux] using htol
  | cp a c e neg =>
      let θ := dyadicPhaseAngle e neg
      obtain ⟨u, herror, hlen⟩ := hSK (phaseBlock θ) (phaseBlock_mem_specialUnitary θ) k hk
      refine ⟨u.map (PaddedLetter.controlled a c), ?_, ?_⟩
      · simpa using hlen.trans (Nat.mul_le_mul_left C hsize)
      · rw [evalWord_controlled]
        exact (controlledPhase_clean_error_le a c θ (ctEval u)).trans herror

end Qatlib.Concepts.QftPreparation.LocalQft
