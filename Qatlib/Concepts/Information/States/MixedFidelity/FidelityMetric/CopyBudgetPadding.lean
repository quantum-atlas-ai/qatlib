/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.CopyOperations
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.EventReadout

@[expose] public section

open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

open Qatlib.Foundations.PureStateMath

/-!
# Collective readout of an ordinary-copy stopping operation

Use a complete basis of the maximum input space to represent one
common event measurement. Shorter runs have the same probability
after padding. The prefix effects and linear operations are available
separately through `CopyOperations`.

The event readout convention follows [Watrous2018].

## References

* [Watrous, 2018][Watrous2018]
-/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder MatrixOrder Kronecker

namespace Qatlib.Concepts.MixedFidelity.FidelityMetric.CopyBudgetPadding
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MixedFidelity.FidelityMetric.EventReadout

/-- Any complete known input basis names a causal stopping computation's final event effects. The basis does not depend on the unknown physical state or hypothesis. -/
def CausalStopping.toReadout {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
    {Q D : ℕ} (P : CausalStopping I Ω Q) (e : Fin D ≃ Copies I Q) : EventPOVM D Ω where
  effect s := (P.cumulative Q s).submatrix e e
  positive s hs := (P.cumulative_positive s hs Q).submatrix e
  empty := by rw [P.cumulative_empty]; rfl
  total := by rw [P.cumulative_total]; exact Matrix.submatrix_one_equiv e
  add s t hs ht hst := by rw [P.cumulative_add s t hs ht hst Q]; rfl

/-- Q ordinary copies in the same one known complete coordinate basis. -/
def encodedCopies {I : Type*} {Q D : ℕ} (e : Fin D ≃ Copies I Q) (v : I → ℂ) : QState (Fin D) :=
  fun i => copies v Q (e i)

/-- A maximum-Q causal stopping computation and its common full-input event readout have identical actual probabilities, for every unknown normalized input and every output event. -/
theorem CausalStopping.toReadout_probability {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
    {Q D : ℕ} (P : CausalStopping I Ω Q) (e : Fin D ≃ Copies I Q)
    (v : I → ℂ) (hv : ∑ i,v i*star (v i)=1) (s : Set Ω) :
    (P.toReadout e).born (outerProduct (encodedCopies e v)) s=(P.runProbability v s Q).re := by
  have hd : outerProduct (encodedCopies e v)=(pure (copies v Q)).submatrix e e := by
    ext i j
    rfl
  change (Matrix.trace ((P.cumulative Q s).submatrix e e*outerProduct (encodedCopies e v))).re=_
  rw [hd,Matrix.submatrix_mul_equiv,trace_submatrix_equiv,P.cumulative_probability v hv s Q]

end Qatlib.Concepts.MixedFidelity.FidelityMetric.CopyBudgetPadding

namespace Qatlib.Concepts.MixedFidelity.FidelityMetric.CopyBudgetPadding
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-- A normalized input's actual maximum-Q ordinary-copy computation has one common full-input real-event readout with exactly the same output law; padding and effect representation are derived internally. -/
theorem OrdinaryCopyStopping.readout_probability {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
    {Q D : ℕ} (P : OrdinaryCopyStopping I Ω Q) (e : Fin D ≃ Copies I Q)
    (v : I → ℂ) (hv : ∑ i,v i*star (v i)=1) (s : Set Ω) :
    (P.toCausal.toReadout e).born (outerProduct (encodedCopies e v)) s=(P.runProbability v s Q).re := by
  rw [P.toCausal.toReadout_probability e v hv s,P.run_eq]

end Qatlib.Concepts.MixedFidelity.FidelityMetric.CopyBudgetPadding
