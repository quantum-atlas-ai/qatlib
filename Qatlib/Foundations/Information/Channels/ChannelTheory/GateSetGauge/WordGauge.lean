/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Gauge changes of first-order circuit predictions

A linearized circuit propagates its ideal state and its additive first-order
correction through the same sequence. Compensating changes of initialization,
gate insertions, and readout leave the linearized prediction invariant.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.ChannelTheory.GateSetGauge

variable {R V Gate : Type*} [Semiring R] [AddCommGroup V] [Module R V]

/-- Run a gate word chronologically. Each gate's additive first-order insertion
acts on the ideal input to that gate. -/
def runLinearized (g e : Gate → V →ₗ[R] V) : List Gate → V × V → V × V
  | [], x => x
  | a :: as, (x, dx) => runLinearized g e as (g a x, g a dx + e a x)

/-- The first-order gate correction under a simultaneous change of representation.
For a physical gate whose inverse is its adjoint, this is the increment in
Eq. (7) of arXiv:2010.12235v1 multiplied by the ideal gate. -/
def gaugeCorrection (Q g e : V →ₗ[R] V) : V →ₗ[R] V :=
  e + Q.comp g - g.comp Q

/-- For each gate with a left inverse, the source change of its relative error
induces the additive correction used by the linearized circuit. -/
theorem relative_error_composition (Q g gInv e : V →ₗ[R] V)
    (hInv : Function.LeftInverse gInv g) :
    (e + Q - (g.comp Q).comp gInv).comp g = gaugeCorrection Q g (e.comp g) := by
  ext x
  simp [gaugeCorrection, hInv x]

/-- Changing the gate corrections and the initial correction shifts the final
correction by the gauge map applied to the final ideal state. -/
theorem run_linearized_gauge (g e : Gate → V →ₗ[R] V) (Q : V →ₗ[R] V)
    (word : List Gate) (x dx : V) :
    runLinearized g (fun a => gaugeCorrection Q (g a) (e a)) word (x, dx + Q x) =
      let out := runLinearized g e word (x, dx)
      (out.1, out.2 + Q out.1) := by
  induction word generalizing x dx with
  | nil => rfl
  | cons a word ih =>
    have h : g a (dx + Q x) + gaugeCorrection Q (g a) (e a) x =
        (g a dx + e a x) + Q (g a x) := by
      simp only [map_add, gaugeCorrection, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.comp_apply]
      abel
    simp only [runLinearized, h]
    exact ih (g a x) (g a dx + e a x)

variable {Y : Type*} [AddCommGroup Y] [Module R Y]

/-- The first-order readout combines ideal and corrected final states. -/
def predictLinearized (readout readoutError : V →ₗ[R] Y) (out : V × V) : Y :=
  readout out.1 + readout out.2 + readoutError out.1

/-- The simultaneous preparation, gate and readout changes in Eq. (7) leave
the linearized prediction invariant for each circuit word and outcome. -/
theorem predict_linearized_gauge (g e : Gate → V →ₗ[R] V) (Q : V →ₗ[R] V)
    (readout readoutError : V →ₗ[R] Y) (word : List Gate) (x dx : V) :
    predictLinearized readout (readoutError - readout.comp Q)
        (runLinearized g (fun a => gaugeCorrection Q (g a) (e a)) word (x, dx + Q x)) =
      predictLinearized readout readoutError (runLinearized g e word (x, dx)) := by
  rw [run_linearized_gauge]
  simp only [predictLinearized, map_add, LinearMap.sub_apply, LinearMap.comp_apply]
  abel

/-- For the gate-relative form of the source errors, Eq. (7) preserves the
complete first-order prediction for every word. -/
theorem predict_relative_error_gauge (g gInv e : Gate → V →ₗ[R] V)
    (hInv : ∀ a, Function.LeftInverse (gInv a) (g a)) (Q : V →ₗ[R] V)
    (readout readoutError : V →ₗ[R] Y) (word : List Gate) (x dx : V) :
    predictLinearized readout (readoutError - readout.comp Q)
        (runLinearized g (fun a => (e a + Q - ((g a).comp Q).comp (gInv a)).comp (g a))
          word (x, dx + Q x)) =
      predictLinearized readout readoutError
        (runLinearized g (fun a => (e a).comp (g a)) word (x, dx)) := by
  simp only [relative_error_composition _ _ _ _ (hInv _)]
  exact predict_linearized_gauge g (fun a => (e a).comp (g a)) Q
    readout readoutError word x dx

/-- Run a chronological gate word in a fixed representation. -/
def runGateWord (g : Gate → V → V) : List Gate → V → V
  | [], x => x
  | a :: as, x => runGateWord g as (g a x)

/-- Changing basis on every constituent gate transports the entire circuit
state. This is the simultaneous similarity in arXiv:2010.12235v1, Eq. (8),
and arXiv:2009.07301v2, Eqs. (15) and (34). -/
theorem run_gate_word_similarity (g : Gate → V →ₗ[R] V) (M : V ≃ₗ[R] V)
    (word : List Gate) (x : V) :
    runGateWord (fun a v => M (g a (M.symm v))) word (M x) =
      M (runGateWord (fun a v => g a v) word x) := by
  induction word generalizing x with
  | nil => rfl
  | cons a word ih =>
    simp only [runGateWord, LinearEquiv.symm_apply_apply]
    exact ih (g a x)

/-- Applying the inverse basis change to the readout preserves each predicted
full-circuit outcome, with the preparation transformed by the same basis
change as the gates. -/
theorem gate_word_prediction_similarity (g : Gate → V →ₗ[R] V) (M : V ≃ₗ[R] V)
    (readout : V →ₗ[R] Y) (word : List Gate) (x : V) :
    readout (M.symm (runGateWord (fun a v => M (g a (M.symm v))) word (M x))) =
      readout (runGateWord (fun a v => g a v) word x) := by
  rw [run_gate_word_similarity, LinearEquiv.symm_apply_apply]

end Qatlib.Foundations.ChannelTheory.GateSetGauge
