/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mirror.Encoded

@[expose] public section

/-!
# Lower bounds for the conjugated P₀ and P₁ reflections

The blank computational input and all requested outcomes lie in the
retained space. No behavior on a discarded basis word is prescribed.
A bare phase test on a zero register is a separate operation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Mirror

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

open Qatlib.Papers.LindbladSim16.MainResults.GateBound hiding width
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {r h : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Preparation
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

variable {K : Type} [Fintype K] [DecidableEq K]

open Filter

variable (hh : 1 ≤ h) (e : Encoding n r h W)

/-- Correctness only on the specified one-indicator events. -/
def Accurate (b : Bool) (f : Table n) (U : Module.End ℂ (Operator (dim W))) : Prop :=
  ∀ s, |measure hh e s U - response b f s r| ≤ accuracy n

theorem separated (b : Bool) (hr : 0 < r) (f f' : Table n)
    (U V : Module.End ℂ (Operator (dim W)))
    (h₁ : Accurate hh e b f U) (h₂ : Accurate hh e b f' V)
    (h₃ : finiteDiamondNorm (U-V) ≤ ENNReal.ofReal (accuracy n)) :
    f = f' := by
  by_contra hn
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hn
  have hu := abs_le.mp (h₁ s)
  have hv := abs_le.mp (h₂ s)
  have hw := abs_le.mp (measure_close hh e s U V h₃)
  apply not_le_of_gt (response_gap b hs hr)
  exact abs_le.mpr ⟨by linarith only [hu,hv,hw],by linarith only [hu,hv,hw]⟩

/-- An implementation matching the full-word reflected probabilities
on the retained basis automatically passes the address tests. -/
theorem exact_readout (b : Bool) (f : Table n) (U : Module.End ℂ (Operator (dim W)))
    (hu : ∀ a, (U (start e) (e a) (e a)).re =
      ‖mirror b f r a.val (origin n r)‖^2) :
    ∀ s, measure hh e s U = response b f s r := by
  intro s
  refine Eq.trans (observe_eq hh ((relabel s).trans e) s (U (start e))) ?_
  rw [response]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (U (start e) (e (relabel s (retained hh s k)))
    (e (relabel s (retained hh s k)))).re = _
  exact (hu (relabel s (retained hh s k))).trans (congrArg
    (fun x : Word n r => ‖mirror b f r x (origin n r)‖^2) (switch hh s k))

/-- With b=false this is the first-register test P₀, with b=true the
joint test P₁. Both estimates refer to the complete basis change and
its inverse. For either choice one table defeats every local program
of the printed size, even at the designated inverse-step tolerance. -/
theorem reflections_false {C : ℝ} (hc : 0 ≤ C) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ b : Bool, ∀ (W : Type) [Fintype W] [DecidableEq W],
      Fintype.card W ≤ 2^n →
      ∀ e : Encoding n (stages n) (records n) W, ∃ f : Table n,
        (data f).scale = 1 ∧
        ∀ (A : Type) [Fintype A] [DecidableEq A] (g : ℕ) (u : Program W A g),
          (g:ℝ) ≤ C*estimate n →
          ∃ s, B*tolerance n < |measure (records_pos n) e s (realize u).map -
            response b f s (stages n)| := by
  filter_upwards [Selector.asymptotic (show 0 ≤ 792*C by positivity) 2,
    eventually_ge_atTop 8,error_ratio B] with n hg hn he
  intro b W _ _ hw e
  obtain ⟨f,hf⟩ := Selector.unavailable (W := W) (P := Accurate (records_pos n) e b)
    hw hg (separated (records_pos n) e b (stages_pos n))
  refine ⟨f,normalized f,?_⟩
  intro A _ _ g u hu
  have hk : (g:ℝ) ≤ 792*C*(n:ℝ)^2 := by
    linarith only [hu,mul_le_mul_of_nonneg_left (estimate_bound hn) hc]
  by_contra! h
  exact hf A g u (Nat.le_floor hk) (fun s => (h s).trans he)

end Qatlib.Papers.LindbladSim16.MainResults.Mirror
