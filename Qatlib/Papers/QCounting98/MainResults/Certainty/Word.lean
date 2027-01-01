/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Certainty.Equations

@[expose] public section

/-!
# An explicit access sequence for the final phase correction on p. 5
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Certainty

open Real (pi sin cos)
open Qatlib.Papers.AmpEstBrass00.MainResults.Phases

variable {θ α φ ϕ : ℝ}

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open AmplitudeAmplificationCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Preparation, its inverse, a phase on the marked space, a phase on the single
initial state, and an overall minus sign. The program below uses unit phases. -/
inductive Instruction
  | forward
  | backward
  | marked (u : ℂ)
  | seed (v : ℂ)
  | negate

/-- Apply one instruction in the full space. -/
def act (A : E ≃ₗᵢ[ℂ] E) (e : E) (P : E →L[ℂ] E) : Instruction → E → E
  | .forward => A
  | .backward => A.symm
  | .marked u => fun x => x + (u-1) • P x
  | .seed v => fun x => x + ((v-1)*inner ℂ e x) • e
  | .negate => fun x => -x

/-- Read the access sequence in execution order. -/
def run (A : E ≃ₗᵢ[ℂ] E) (e : E) (P : E →L[ℂ] E) (w : List Instruction) (x : E) : E :=
  w.foldl (fun v i => act A e P i v) x

/-- Count preparation accesses in both directions. -/
def calls (w : List Instruction) : ℕ :=
  w.countP (fun i => match i with | .forward | .backward => true | _ => false)

/-- Count phase applications on the marked subspace. -/
def marks (w : List Instruction) : ℕ :=
  w.countP (fun i => match i with | .marked _ => true | _ => false)

/-- One iteration with initial-state phase `v` and marked-state phase `u`. -/
def block (v u : ℂ) : List Instruction :=
  [.marked u, .backward, .seed v, .forward, .negate]

/-- The ordinary steps, including the initial application of the preparation. -/
def ordinary : ℕ → List Instruction
  | 0 => [.forward]
  | m+1 => ordinary m ++ block (-1) (-1)

/-- A final step with the matched phases. -/
def adjusted (m : ℕ) (φ ϕ : ℝ) : List Instruction :=
  ordinary m ++ block (phase φ) (phase ϕ)

/-- Each ordinary step uses one forward and one backward application. -/
theorem ordinary_cost (m : ℕ) : calls (ordinary m) = 2*m+1 ∧ marks (ordinary m) = m := by
  induction m with
  | zero => simp [ordinary, calls, marks]
  | succ m ih =>
    rw [ordinary]
    simp [calls, marks, block] at *
    omega

/-- The adjusted step adds two preparation accesses and one marked phase. -/
theorem adjusted_cost (m : ℕ) (φ ϕ : ℝ) :
    calls (adjusted m φ ϕ) = 2*(m+1)+1 ∧ marks (adjusted m φ ϕ) = m+1 := by
  have h := ordinary_cost m
  simp [adjusted, calls, marks, block] at *
  omega

omit [CompleteSpace E] in
/-- The exact state of the ordinary part agrees with the rank-one amplified state. -/
theorem ordinary_action (A : E ≃ₗᵢ[ℂ] E) (e : E) (P : E →L[ℂ] E) (m : ℕ) :
    run A e P (ordinary m) e = (step A e P)^[m] (A e) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold run at ih
    rw [ordinary, run, List.foldl_append, ih, Function.iterate_succ_apply']
    simp only [block, List.foldl_cons, List.foldl_nil, act, step, zeroSign]
    rw [show (-1 : ℂ) - 1 = -2 by norm_num, neg_smul, ← sub_eq_add_neg, neg_mul, neg_smul,
      ← sub_eq_add_neg]

/-- The final state comes from the phase iterate on the actual post-prefix vector. -/
theorem adjusted_action (A : E ≃ₗᵢ[ℂ] E) (e : E) (G : ClosedSubmodule ℂ E) (m : ℕ)
    (φ ϕ : ℝ) :
    let P := G.toSubmodule.starProjection
    run A e P (adjusted m φ ϕ) e =
      amplitudeEstimationPhaseIterate A e G φ ϕ ((step A e P)^[m] (A e)) := by
  intro P
  have h := ordinary_action A e P m
  unfold run at h
  rw [adjusted, run, List.foldl_append, h]
  rfl

end Qatlib.Papers.QCounting98.MainResults.Certainty
