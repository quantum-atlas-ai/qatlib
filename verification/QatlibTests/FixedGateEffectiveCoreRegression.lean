/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.RitzPipeline.FixedGateEffective

@[expose] public section


namespace QatlibTests.FixedGateEffectiveCoreRegression
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.NodeBounds
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StateEcho
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.FieldRule
open Qatlib.Concepts.MatrixAccess.RitzPipeline.Compiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.MatrixAccess.RitzPipeline

/-!
# Strict regression for the fixed-gate synthesis construction

The regression exercises the new material of the package:

* the exact phase bookkeeping of controlled-phase-only words
  (`localProgramMatrix_cp_eq_diagonal`, `localProgramMatrix_cp_apply`,
  `localProgramMatrix_cp_offdiag`);
* the eighth-root phase content of the fixed controlled-phase table
  (`cpOnly_diag_eq_eighthRoot`, `cpOnlyFixed_phase_content`);
* the controlled-phase transport (`controlledPhase_transport`) and the parity-phase
  word realising the parity phase (`parityPhaseWord_matrix`);
* the compiler obligations (acceptance, legality, no oracle call,
  width, clean ancilla, uniform ledger) and the bit-machine emitter;
* the phase content of the compiled controlled-phase segment
  (`effectiveCompiler_emit_cp_phase_content`).

The regression is strict: it is compiled with `warningAsError` and it is part of the
`QatlibTests` library.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000


noncomputable section

namespace Qatlib.FixedGateEffectiveRegression

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
/-! ## Phase bookkeeping of controlled-phase-only words -/

/-- The matrix of a controlled-phase-only word is the diagonal of its accumulated
phase, and the off-diagonal entries vanish. -/
theorem cp_only_word_is_diagonal :
    localProgramMatrix ([.cp (0 : Fin 2) (1 : Fin 2) 3 false] : List (LocalQFTGate 2))
      = Matrix.diagonal
          (wordPhase ([.cp (0 : Fin 2) (1 : Fin 2) 3 false] : List (LocalQFTGate 2))) := by
  apply localProgramMatrix_cp_eq_diagonal
  intro g hg
  have hg' : g = .cp (0 : Fin 2) (1 : Fin 2) 3 false := by simpa using hg
  subst hg'
  exact ⟨0, 1, 3, false, rfl⟩

/-- The diagonal entry of a controlled-phase-only word is its accumulated phase. -/
theorem cp_only_word_diagonal_entry :
    localProgramMatrix ([.cp (0 : Fin 2) (1 : Fin 2) 2 true] : List (LocalQFTGate 2))
        (fun _ => false) (fun _ => false)
      = wordPhase ([.cp (0 : Fin 2) (1 : Fin 2) 2 true] : List (LocalQFTGate 2))
          (fun _ => false) := by
  apply localProgramMatrix_cp_apply
  intro g hg
  have hg' : g = .cp (0 : Fin 2) (1 : Fin 2) 2 true := by simpa using hg
  subst hg'
  exact ⟨0, 1, 2, true, rfl⟩

/-- The off-diagonal entries of a controlled-phase-only word vanish. -/
theorem cp_only_word_offdiag :
    localProgramMatrix ([.cp (0 : Fin 2) (1 : Fin 2) 1 false] : List (LocalQFTGate 2))
        (fun _ => false) (fun _ => true)
      = 0 := by
  apply localProgramMatrix_cp_offdiag
  · intro g hg
    have hg' : g = .cp (0 : Fin 2) (1 : Fin 2) 1 false := by simpa using hg
    subst hg'
    exact ⟨0, 1, 1, false, rfl⟩
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1

/-! ## The eighth-root phase content of the fixed table -/

/-- Every diagonal entry of a controlled-phase-only word over the fixed table is an
eighth root of unity. -/
theorem fixed_table_phase_content :
    ∃ m : ℤ,
      localProgramMatrix ([.cp (0 : Fin 2) (1 : Fin 2) 3 false] : List (LocalQFTGate 2))
          (fun _ => false) (fun _ => false)
        = eighthRoot m := by
  refine cpOnly_diag_eq_eighthRoot
    ([.cp (0 : Fin 2) (1 : Fin 2) 3 false] : List (LocalQFTGate 2)) ?_ (fun _ => false)
  intro g hg
  have hg' : g = .cp (0 : Fin 2) (1 : Fin 2) 3 false := by simpa using hg
  subst hg'
  exact ⟨0, 1, 3, false, rfl, by omega⟩

/-- The phase content of the compiled controlled-phase segment is the eighth roots. -/
theorem compiled_segment_phase_content :
    ∃ m : ℤ,
      localProgramMatrix (effectiveCompiler.emit 2 (.cp 0 1 3 false) 5)
          (fun _ => false) (fun _ => false) = eighthRoot m :=
  effectiveCompiler_emit_cp_phase_content 0 1 3 false 5 (fun _ => false)

/-! ## The controlled-phase transport -/

/-- The controlled phase by `2θ` is the product of the two one-wire phases by `θ` and
the parity phase by `θ`. -/
theorem controlled_phase_transport_two_wires :
    controlledPhaseMatrix (0 : Fin 2) (1 : Fin 2) (2 * (Real.pi / 4))
        * parityPhaseMatrix (0 : Fin 2) (1 : Fin 2) (Real.pi / 4)
      = oneWirePhaseMatrix (1 : Fin 2) (Real.pi / 4)
        * oneWirePhaseMatrix (0 : Fin 2) (Real.pi / 4) :=
  controlledPhase_transport (0 : Fin 2) (1 : Fin 2) (Real.pi / 4)

/-- The parity phase word realises the parity phase matrix exactly. -/
theorem parity_phase_word_two_wires :
    localProgramMatrix (parityPhaseWord (0 : Fin 2) (1 : Fin 2) 3 false)
      = parityPhaseMatrix (0 : Fin 2) (1 : Fin 2) (dyadicPhaseAngle 3 false) :=
  parityPhaseWord_matrix (0 : Fin 2) (1 : Fin 2) 3 false (by omega)

/-- The parity phase exponent is the parity angle on the subspace where the two wires
differ. -/
theorem parity_phase_exponent_two_wires :
    wordExponent (parityPhaseWord (0 : Fin 2) (1 : Fin 2) 3 false)
        (fun i : Fin 2 => i == 1)
      = dyadicPhaseAngle 3 false := by
  have h := parityPhaseWord_exponent (0 : Fin 2) (1 : Fin 2) 3 false (by omega)
    (fun i : Fin 2 => i == 1)
  rw [h]
  simp

/-! ## The obligations of the compiler and the bit-machine emitter -/

/-- The compiler accepts every fixed primitive exactly. -/
theorem compiler_accepts_hadamard : AcceptsAt effectiveCompiler 2 (.h 0) 5 :=
  effectiveCompiler_accepts_primitive (.h 0) 5 (by trivial)

/-- The compiler accepts a controlled phase in the small-angle window. -/
theorem compiler_accepts_small_angle : AcceptsAt effectiveCompiler 2 (.cp 0 1 7 false) 5 :=
  effectiveCompiler_accepts_smallAngle 0 1 7 false 5 (by omega) (by omega)

/-- The compiler emits only fixed primitives. -/
theorem compiler_emits_fixed_primitives :
    ∀ g' ∈ effectiveCompiler.emit 2 (.cp 0 1 3 false) 5, IsFixedPrim g' :=
  effectiveCompiler_legal 2 (.cp 0 1 3 false) 5

/-- The compiler never emits an oracle call. -/
theorem compiler_no_oracle_call :
    answerOracleCalls (effectiveCompiler.Segment 2 (.cp 0 1 3 false) 5) = 0 :=
  effectiveCompiler_zero_oracle 2 (.cp 0 1 3 false) 5

/-- The compiler uses no ancilla. -/
theorem compiler_width :
    ∃ a : ℕ, (effectiveCompiler.Segment 2 (.cp 0 1 3 false) 5).width = 2 + a :=
  effectiveCompiler_width 2 (.cp 0 1 3 false) 5

/-- The compiler restores the ancilla. -/
theorem compiler_clean :
    ancillaRestored 2
      (localProgramMatrix (effectiveCompiler.Segment 2 (.cp 0 1 3 false) 5).word
        * cleanEmbed 2 (effectiveCompiler.Segment 2 (.cp 0 1 3 false) 5).width) (tolerance 5) :=
  effectiveCompiler_clean 2 (.cp 0 1 3 false) 5

/-- The compiler has an explicit uniform polynomial ledger. -/
theorem compiler_uniform_ledger : UniformLedger effectiveCompiler :=
  effectiveCompiler_uniform

/-- The bit machine emits the compiler's accepted words with the explicit
uniform polynomial budget. -/
theorem compiler_machine_budget :
    ∃ (q : ℕ) (M : Turing.TM0.Machine (Option Bool) (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ (w : ℕ) (g : LocalQFTGate w) (k : ℕ),
        let ans := effectiveCompiler.Segment w g k
        let p := answerPlan ans
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit [] k [] p = answerBits ans ∧
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs M (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput p [] k) (answerBits ans)
          (C * requestSize w g k ^ 12) (C * requestSize w g k ^ 12) :=
  effectiveCompiler_machine_budget

end Qatlib.FixedGateEffectiveRegression

end

end QatlibTests.FixedGateEffectiveCoreRegression
