/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Preparation.Measure

@[expose] public section

/-!
# Preparation lower bound with a fixed encoding

A table-dependent circuit may use arbitrary clean work qubits. Failure
is visible already in a single weight-one event after the discard.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Preparation

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W]

open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {r h : ℕ}

variable (hh : 1 ≤ h) (e : Encoding n r h W)

/-- An arbitrary data operation passes if it reproduces just the
weight-one event probabilities to the indicated additive accuracy. -/
def Accurate (f : Table n) (U : Module.End ℂ (Operator (dim W))) : Prop :=
  ∀ s, |observe hh e s (U (probe ∅)) - expected f s r| ≤ accuracy n

theorem separated (hr : 0 < r) (f f' : Table n)
    (U V : Module.End ℂ (Operator (dim W)))
    (h₁ : Accurate hh e f U) (h₂ : Accurate hh e f' V)
    (h₃ : finiteDiamondNorm (U-V) ≤ ENNReal.ofReal (accuracy n)) :
    f = f' := by
  by_contra hn
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hn
  have hu := abs_le.mp (h₁ s)
  have hv := abs_le.mp (h₂ s)
  have hw := abs_le.mp (observe_close hh e s U V (accuracy_pos n).le h₃)
  apply not_le_of_gt (expected_gap hs hr)
  exact abs_le.mpr ⟨by linarith only [hu,hv,hw],by linarith only [hu,hv,hw]⟩

/-- A near-exact implementation of the retained state must give the
correct outcome probabilities for all the single-jump events. -/
theorem accurate_of_trace {f : Table n} {U : Module.End ℂ (Operator (dim W))}
    {Y : Operator (dim W)} (hy : Preserves e f Y)
    (hu : (U (probe ∅) - Y).traceNorm ≤ accuracy n) :
    Accurate hh e f U := by
  intro s
  rw [←observe_preserves hh e s hy]
  exact (observe_error hh e s _ _).trans hu

/-- Explicit vector of retained amplitudes, set to zero off the code. -/
def vector (f : Table n) : Fin (dim W) → ℂ :=
  Function.extend e (fun a =>
    beforeWord ((data f).rows (step r)) none (zeroLabel (width n) 1) a.val)
    (fun _ => 0)

/-- Pure, generally subnormalized retained operator. -/
def retainedState (f : Table n) : Operator (dim W) :=
  Matrix.of fun i j => vector e f i * star (vector e f j)

theorem retained_preserves (f : Table n) : Preserves e f (retainedState e f) := by
  intro a
  rw [retainedState,Matrix.of_apply,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_re,vector,e.injective.extend_apply]

/-- Uniform finite obstruction independent of r and of the cutoff, as
long as that cutoff retains all one-jump records. -/
theorem hard_event [DecidableEq W] (hr : 0 < r)
    (hw : Fintype.card W ≤ 2^n) (hg : (548+66*n)*g < 2^n) :
    ∃ f : Table n, (data f).scale = 1 ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] (l : ℕ) (u : Program W A l),
        l ≤ g → ∃ s,
          accuracy n < |observe hh e s ((realize u).map (probe ∅)) - expected f s r| := by
  obtain ⟨f,hf⟩ := Selector.unavailable (W := W) (P := Accurate hh e) hw hg
    (separated hh e hr)
  refine ⟨f,normalized f,?_⟩
  intro A _ _ l u hl
  by_contra! h
  exact hf A l u hl h

end Qatlib.Papers.LindbladSim16.MainResults.Preparation
