/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.ZeroReflection

/-!
# A measurement-free phase from any computed flag

An actual native word, an angle, and the literal adjoint of the word
realize the coherent conjugation in Eq. (210) of [GluzaEtAl2024ImagDBrak].
The forward word may carry an input-dependent sign. No conversion of
a measurement-based inverse into a unitary is required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.CoherentPulse

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli FinalControl ControlAction ReferencedBranches

variable {N : ℕ}
open PairedPhase

/-- Run the given word first and its adjoint last. -/
def pulse (gs : List (Instruction N)) (t : Fin N) (θ : ℝ) : Trace N :=
  emit gs ++ [.phase t θ] ++ emit (reverseWord gs)

/-- Reversing a native word twice is the original literal gate list. -/
theorem reverse_reverse (gs : List (Instruction N)) :
    reverseWord (reverseWord gs) = gs := by
  have hi : reverseGate ∘ (reverseGate : Instruction N → Instruction N) = id := by
    funext g
    cases g <;> simp [reverseGate]
  simp [reverseWord, List.map_reverse, hi]

/-- The chronological program is the paired expansion with the inverse
word on the left of the matrix expression. -/
theorem paired_reverse (gs : List (Instruction N)) (t : Fin N) (θ : ℝ) :
    pulse gs t θ = paired (reverseWord gs) t θ := by
  rw [paired, reverse_reverse]
  rfl

private theorem gates_emit (gs : List (Instruction N)) : gates (emit gs) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact congrArg (g :: ·) ih

/-- Each forward T or CZ is paid again in the literal inverse. -/
theorem pulse_cost {gs : List (Instruction N)} {a b : ℕ} (hc : Costs (emit gs) a b 0 0)
    (t : Fin N) (θ : ℝ) :
    Costs (pulse gs t θ) (2*a) (2*b) 0 1 ∧ phases (pulse gs t θ) = [(t,θ)] := by
  rw [Costs,gates_emit] at hc
  have hi : reflectionLegal (lower (reverseWord gs)) := by
    rw [lower_reverse]
    exact reflectionAdjoint_legal _ hc.1
  have h := (paired_spec _ hi t θ).1
  rw [(reverse_cost _).1, (reverse_cost _).2, hc.2.1, hc.2.2.1, ← paired_reverse] at h
  refine ⟨h,?_⟩
  rw [pulse, phases_append, phases_append, no_phases, no_phases]
  rfl

/-- On a basis input only the computed flag matters. Any sign carried
by the intermediate basis vector is canceled by the actual adjoint. -/
theorem pulse_basis {gs : List (Instruction N)} {a b : ℕ} (hc : Costs (emit gs) a b 0 0)
    (t : Fin N) (θ : ℝ) {x y : Reg N} {c : ℂ}
    (he : ApplyGate (effect (emit gs)) (Ket x) = c • Ket y) :
    Acts (pulse gs t θ) (.mcp θ false) t 0 x (y t) := by
  have hl := hc.1
  rw [gates_emit] at hl
  have hu := Matrix.mem_unitaryGroup_iff'.mp (reflectionProgramMatrix_unitary _ hl)
  rw [Matrix.star_eq_conjTranspose] at hu
  have hi : effect (emit (reverseWord gs)) * effect (emit gs) = 1 := by
    rw [effect_emit, effect_emit, lower_reverse, reflectionAdjoint_matrix _ hl, hu]
  rw [Acts,pulse,effect_append,effect_append,applyGate_mul,applyGate_mul,he,
    reflectionApplyGate_smul,phase_basis,smul_comm c,← he,reflectionApplyGate_smul,
    ← applyGate_mul,hi,applyGate_one,phaseValue,output,Function.update_eq_self,scale,pow_zero,
    one_mul]

end Qatlib.Papers.ImagDBrak24.MainResults.CoherentPulse
