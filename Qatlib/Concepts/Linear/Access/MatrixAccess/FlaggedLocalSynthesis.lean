/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Access.MatrixAccess.FrameFilterProd
public import Qatlib.Concepts.Linear.Access.MatrixAccess.KnownFrameSynth.KnownFrameLocalSynthesis
public import Mathlib.Data.Matrix.Block

/-!
# Local flagged filtering and the control access condition

A known frame determines a clean local circuit on the flag and data register.
The synthesis uses continuous one-qubit gates and CNOT. A separate conjugation
argument shows why an unknown oracle, specified only as a channel, cannot in
general supply the controlled gate needed by a coherent word.
-/

@[expose] public section

namespace Qatlib.Concepts.MatrixAccess.MatrixBackend

open Matrix
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

noncomputable section

/-- Reindexes the flagged range filter to a qubit register using the caller's layout. -/
def registerFrameFilter {n : ℕ} {H J : Type} [Fintype H] [DecidableEq H]
    [Fintype J] [DecidableEq J]
    (layout : Bool × H ≃ Reg n) (F : Matrix H J ℂ) : Matrix (Reg n) (Reg n) ℂ :=
  (frameFlagFilter F).submatrix layout.symm layout.symm

/-- An arbitrary isometric frame, including a non-coordinate frame, yields a
legal clean local circuit for the complete flagged filter. Its successful block
is the range projector, and the synthesis consumes zero oracle calls. -/
theorem frame_filter_clean_local_synthesis {n : ℕ} {H J : Type}
    [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    (layout : Bool × H ≃ Reg n) (F : Matrix H J ℂ) (hF : IsIsometry F) :
    (∃ gs : List (ReflectionGate (n + (n + 1))),
      reflectionLegal gs ∧ gs.length ≤ 128 * (n + 1) ^ 2 * 4 ^ n ∧
      QueryCount (reflectionCompile gs) = 0 ∧ GateCount (reflectionCompile gs) = gs.length ∧
      ∀ ψ : QState (Reg n), Run 1 (reflectionCompile gs) (knownFrameEmbed n ψ) =
        knownFrameEmbed n (registerFrameFilter layout F *ᵥ ψ)) ∧
    ∀ x y : H, registerFrameFilter layout F (layout (false, x)) (layout (false, y)) =
      rangeProjector F x y := by
  obtain ⟨hU, hblock⟩ := frame_filter_actual_unitary_and_success_block H J F hF
  let U := frameFlagFilter F
  let ρ := Matrix.reindexAlgEquiv ℂ ℂ layout
  have hstar : (registerFrameFilter layout F)ᴴ = ρ Uᴴ := rfl
  have hun : registerFrameFilter layout F ∈ Matrix.unitaryGroup (Reg n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hstar]
    change ρ U * ρ Uᴴ = 1
    rw [← map_mul, show U * Uᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp hU, map_one]
  exact ⟨known_unitary_actual_clean_local_synthesis n _ hun, fun x y => by
    simpa [registerFrameFilter] using hblock x y⟩

/-- The controlled action of a matrix, with an identity on the inactive branch. -/
def controlledMatrix {I : Type} [DecidableEq I] (U : Matrix I I ℂ) :
    Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks 1 0 0 U

/-- The linear map on density operators induced by a matrix. -/
def conjugationMap {I : Type} [Fintype I] (U : Matrix I I ℂ) :
    Matrix I I ℂ → Matrix I I ℂ :=
  fun X => U * X * Uᴴ

/-- Uncontrolled conjugation erases the global sign, whereas coherent control
changes an off-diagonal control block on every nonempty data register. -/
theorem controlled_conjugation_distinguishes_sign (I : Type) [Fintype I]
    [DecidableEq I] [Nonempty I] :
    conjugationMap (1 : Matrix I I ℂ) = conjugationMap (-1) ∧
    conjugationMap (controlledMatrix (1 : Matrix I I ℂ)) ≠
      conjugationMap (controlledMatrix (-1 : Matrix I I ℂ)) := by
  have hsign : (1 : Matrix I I ℂ) ≠ -1 := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty I›
    have hi := congrFun (congrFun h i) i
    norm_num [Matrix.one_apply] at hi
  refine ⟨?_, ?_⟩
  · funext X
    simp [conjugationMap]
  · intro h
    let X : Matrix (I ⊕ I) (I ⊕ I) ℂ := Matrix.fromBlocks 1 1 1 1
    have hX := congrFun h X
    have hb := congrArg Matrix.toBlocks₁₂ hX
    apply hsign
    simpa [X, controlledMatrix, conjugationMap, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply] using hb

/-- No transformation of the uncontrolled channel alone produces the controlled
channel for all unitaries on a nonempty register. -/
theorem no_channel_only_control (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    ¬ ∃ lift : (Matrix I I ℂ → Matrix I I ℂ) →
        (Matrix (I ⊕ I) (I ⊕ I) ℂ → Matrix (I ⊕ I) (I ⊕ I) ℂ),
      ∀ U ∈ Matrix.unitaryGroup I ℂ, lift (conjugationMap U) =
        conjugationMap (controlledMatrix U) := by
  rintro ⟨lift, hlift⟩
  have h₁ : (1 : Matrix I I ℂ) ∈ Matrix.unitaryGroup I ℂ := Submonoid.one_mem _
  have h₂ : (-1 : Matrix I I ℂ) ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp
  obtain ⟨h, hc⟩ := controlled_conjugation_distinguishes_sign I
  exact hc ((hlift 1 h₁).symm.trans ((congrArg lift h).trans (hlift (-1) h₂)))

end
end Qatlib.Concepts.MatrixAccess.MatrixBackend
