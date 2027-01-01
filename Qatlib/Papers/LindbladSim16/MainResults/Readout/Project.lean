/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Acceptance
public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Batch
public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Timing

@[expose] public section

/-!
# Joint indicator measurement after prepared unitary evolution
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Readout

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {D m q r : ℕ} {t : ℝ} {ρ : Operator D}

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The Born weight after initializing the control to z, applying U
and projecting onto the actual accepted indicator labels. -/
def event (U : Gate I D) (z : I) (ok : I → Bool) (X : Operator D) : ℝ :=
  let V := indicator D ok * (U * encodingFiber (I := Fin D) z)
  (V * X * Vᴴ).trace.re

omit [DecidableEq I] in
private theorem probability_nonneg (V : Matrix I (Fin D) ℂ) (hρ : IsDensityOperator ρ) :
    0 ≤ (V * ρ * Vᴴ).trace.re :=
  (Complex.nonneg_iff.mp (hρ.1.mul_mul_conjTranspose_same V).trace_nonneg).1

omit [DecidableEq I] in
theorem cyclic (V : Matrix I (Fin D) ℂ) (X : Operator D) :
    (V * X * Vᴴ).trace = (Vᴴ * V * X).trace := by
  rw [Matrix.trace_mul_comm,Matrix.mul_assoc]

theorem probability {U : Gate I D} (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (z : I) (ok : I → Bool) (hρ : IsDensityOperator ρ) :
    0 ≤ event U z ok ρ ∧ event U z ok ρ ≤ 1 := by
  let P := indicator D ok
  let V := U * encodingFiber (I:=Fin D) z
  have hp : Pᴴ = P := (indicator_projector D ok).2
  have hi : P * P = P := (indicator_projector D ok).1
  have hv : Vᴴ * V = 1 := fiber_iso hu z
  have hs : (P*V)ᴴ * (P*V) + ((1-P)*V)ᴴ * ((1-P)*V) = 1 := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,hp,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul]
    rw [Matrix.mul_assoc Vᴴ P,← Matrix.mul_assoc P,hi,← Matrix.mul_assoc Vᴴ P]
    abel_nf
    exact hv
  refine ⟨probability_nonneg _ hρ,?_⟩
  let A := P*V
  let B := (1-P)*V
  have he : (A * ρ * Aᴴ).trace + (B * ρ * Bᴴ).trace = 1 := by
    rw [cyclic,cyclic,← Matrix.trace_add,← Matrix.add_mul,hs,Matrix.one_mul,hρ.2]
  have ha := congrArg Complex.re he
  rw [Complex.add_re,Complex.one_re] at ha
  exact (le_add_of_nonneg_right (probability_nonneg B hρ)).trans_eq ha

end Qatlib.Papers.LindbladSim16.MainResults.Readout
