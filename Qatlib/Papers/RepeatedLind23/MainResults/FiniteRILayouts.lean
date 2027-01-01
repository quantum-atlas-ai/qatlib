/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.FiniteRIError

@[expose] public section

/-!
# Comparing both physical layouts with a chosen target channel

For a finite RI target the collision model itself is exact. Only the
ordinary pulse and initial bath preparation introduce error.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.FiniteRI

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Papers.RepeatedLind23.MainResults.Signal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

variable {D m L : ℕ} {K : Fin m → ℕ}
open Qatlib.Papers.RepeatedLind23.MainResults.Direct
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Papers.RepeatedLind23.MainResults.Ordinary

/-- The prescribed ordered sequence of ideal pulses and exact bath states. -/
def exactMap (a : Terms D L) (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ) (n : ℕ) (t : ℝ) :=
  riComposite (Thermal.baths a.op (fun i => (v i).op) ω t n)
    (fun i => Thermal.state (p i)) t n

/-- Both concrete layouts with the ordinary oracle program in every location. -/
def Layout (F : Operator D → Operator D) (a : Terms D L) (v : ∀ i, Terms D (K i)) (ω : Fin m → ℝ)
    (n : ℕ) (t ε : ℝ) (b : ∀ i, SequenceAt D L (K i)) (u : Fin m → List ℕ) : Prop :=
  let U := fun i => localGate m a (v i) (ω i) (t/n) (b i)
  let B := fun i => Preparation.prepared (u i)
  let W := deferred (L := fun i => Labels L (K i)) U n
  let Y := inputs (L := fun i => Labels L (K i)) (fun i => origin L (K i)) B n
  let f := output (J := fun i => Labels L (K i))
    (fun i => U i * initial (I := Fin D × Fin 2) (origin L (K i))) B n
  let g := fun X : Operator D => (W * (X ⊗ₖ Y) * Wᴴ).traceRight
  W ∈ Matrix.unitaryGroup _ ℂ ∧ Y.PosSemidef ∧ Y.trace = 1 ∧ g = f ∧
    inducedOneNorm (fun X => F X - f X) ≤ ε ∧
    inducedOneNorm (fun X => F X - g X) ≤ ε

/-- The ordinary oracle implementation realizes both layouts without changing
either the preparation list or the error allowance. -/
theorem lift_layout {F : Operator D → Operator D} {a : Terms D L} {v : ∀ i, Terms D (K i)} {ω : Fin m → ℝ}
    {n : ℕ} {t ε : ℝ} {w : ∀ i, Word D L (K i)} {u : Fin m → List ℕ}
    {b : ∀ i, SequenceAt D L (K i)} {d : Fin m → ℕ}
    (hw : inducedOneNorm (fun X => F X - Signal.output (J := fun i => Label L (K i))
      (fun i => columns m a (v i) (ω i) (t/n) (w i))
      (fun i => Preparation.prepared (u i)) n X) ≤ ε)
    (hr : ∀ i, Replaces m a (v i) (ω i) (t/n) (d i) (w i) (b i)) :
    Layout F a v ω n t ε b u := by
  let B := fun i => Preparation.prepared (u i)
  let U := fun i => localGate m a (v i) (ω i) (t/n) (b i)
  obtain ⟨hW,hY,htr,hf⟩ := defer_all (L := fun i => Labels L (K i))
    U (fun i => replacement_unitary (hr i)) (fun i => origin L (K i))
    B (fun i => Preparation.prepared_density (u i)) n
  have he : inducedOneNorm (fun X => F X -
      output (J := fun i => Labels L (K i))
        (fun i => U i * initial (I := Fin D × Fin 2) (origin L (K i))) B n X) ≤ ε := by
    have hc (i : Fin m) : channel (U i * initial (I := Fin D × Fin 2) (origin L (K i))) (B i) =
        channel (columns m a (v i) (ω i) (t/n) (w i)) (B i) :=
      replacement_channel (hr i) _
    simp only [Signal.output,hc]
    exact hw
  refine ⟨hW,hY,htr,funext hf,he,?_⟩
  unfold U B at hf
  simp_rw [hf]
  exact he

end Qatlib.Papers.RepeatedLind23.MainResults.FiniteRI
