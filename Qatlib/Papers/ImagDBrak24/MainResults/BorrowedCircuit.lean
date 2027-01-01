/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.BorrowedPlan
import Mathlib.Tactic.Ring

/-!
# Coherent restoration of borrowed controls

The precomputation uses the original data qubits as conditional
workspace. The inverse native word is executed gate by gate, without
measuring any borrowed wire. The computation and its inverse cancel
the possible relative phase on every branch, even if the condition
on the first two controls is false.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.BorrowedCircuit

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli FinalControl ControlAction BorrowedMoves PairedPhase

variable {N : ℕ}

/-- Apply the full terminal operation between the reduction and its literal inverse. -/
def surround (ms : List (Move N)) (u v t : Fin N) (q : Job) : Trace N :=
  emit (word ms) ++ terminal u v t q ++ emit (reverseWord (word ms))

private theorem gates_emit (gs : List (Instruction N)) : gates (emit gs) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact congrArg (g :: ·) ih

private theorem lowered {ms : List (Move N)} {sites : List (Fin N)} (hs : Safe ms sites) :
    reflectionLegal (lower (word ms)) ∧ tCount (word ms) = 4*ms.length ∧
      czCount (word ms) = 3*ms.length := by
  have h := word_cost hs
  unfold Costs at h
  rw [gates_emit] at h
  exact ⟨h.1,h.2.1,h.2.2.1⟩

/-- All borrowed moves cost four T gates in each direction. Only the
terminal operation can contain a measurement or a variable phase. -/
theorem surround_cost {ms : List (Move N)} {sites : List (Fin N)}
    (hs : Safe ms sites) {u v t : Fin N} (huv : u ≠ v) (hut : u ≠ t)
    (hvt : v ≠ t) (q : Job) :
    Costs (surround ms u v t q) (8*ms.length+7) (6*ms.length+6+feedbackCount q)
      (extra q) (extra q) := by
  obtain ⟨hl,ht,hz⟩ := lowered hs
  have hi : reflectionLegal (lower (reverseWord (word ms))) := by
    rw [lower_reverse]
    exact reflectionAdjoint_legal _ hl
  have hc := native_cost _ hi
  rw [(reverse_cost _).1, (reverse_cost _).2, ht, hz] at hc
  have h := ((word_cost hs).append (terminal_cost huv hut hvt q)).append hc
  unfold surround
  convert h using 1 <;> omega

/-- The middle operation can change the external target. Since the
borrowed sweep is independent of that target, the same scalar appears
before and after the change, and the adjoint recovers the original data. -/
theorem surround_basis {ms : List (Move N)} {sites : List (Fin N)}
    (hs : Safe ms sites) {u v t : Fin N} (huv : u ≠ v) (hut : u ≠ t)
    (hvt : v ≠ t) (ht : t ∉ sites) (q : Job) (x : Reg N) (hr : Ready q (x t)) :
    Acts (surround ms u v t q) q t (extra q) x (update ms x u && update ms x v) := by
  let U := effect (emit (word ms))
  let y := update ms x
  have hy : y t = x t := unchanged hs ht x
  obtain ⟨c,hc⟩ := common_sign hs ht x
  have hx : ApplyGate U (Ket x) = c • Ket y := by
    have h := hc (x t)
    rw [Function.update_eq_self, show x t = update ms x t from hy.symm,
      Function.update_eq_self] at h
    exact h
  have hU : U ∈ Matrix.unitaryGroup (Reg N) ℂ := by
    rw [show U = reflectionProgramMatrix (lower (word ms)) from effect_emit _]
    exact reflectionProgramMatrix_unitary _ (lowered hs).1
  have hi : effect (emit (reverseWord (word ms))) = Uᴴ := by
    rw [effect_emit, lower_reverse, reflectionAdjoint_matrix _ (lowered hs).1]
    exact congrArg Matrix.conjTranspose (effect_emit _).symm
  have hb (z : Bool) :
      ApplyGate Uᴴ (c • Ket (Function.update y t z)) = Ket (Function.update x t z) := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Matrix.star_eq_conjTranspose] at hu
    have hp : c • Ket (Function.update y t z) =
        ApplyGate U (Ket (Function.update x t z)) := (hc z).symm
    rw [hp, ← applyGate_mul, hu, applyGate_one]
  have hready : Ready q (y t) := hy.symm ▸ hr
  unfold Acts surround
  rw [effect_append, effect_append, hi, applyGate_mul, applyGate_mul, hx,
    reflectionApplyGate_smul, terminal_basis huv hut hvt q y hready, hy,
    smul_comm c, reflectionApplyGate_smul, hb]

end Qatlib.Papers.ImagDBrak24.MainResults.BorrowedCircuit
