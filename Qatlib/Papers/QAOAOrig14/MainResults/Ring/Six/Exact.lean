/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six.Polynomial
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six.Parameters
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Upper
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Saturation of the bound at p = 2

The signed six-site circuit outputs only strings of score five.
Since each root sees the ordinary open path, the same angles
attain 5/6 per edge on every sufficiently long ring.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six

open Real Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

private theorem first_step (θ : ℝ) :
    step (θ/2) (π-2*θ) objective *ᵥ expand (fun _ => 1) =
      (phase (5*(π-2*θ)) * phase (-θ)) • expand (first (phase (2*θ))) := by
  rw [step,← Matrix.mulVec_mulVec,cost_first,Matrix.mulVec_smul,mixer_first,smul_smul]
  rfl

private theorem second_step (θ : ℝ) :
    step (π/2-θ) θ objective *ᵥ expand (first (phase (2*θ))) =
      (phase θ * phase (3*(π-2*θ))) • expand (output (phase (2*θ))) := by
  rw [step,← Matrix.mulVec_mulVec,cost_second,Matrix.mulVec_smul,mixer_second,smul_smul]
  rfl

/-- The exact circuit state has the calculated relative amplitudes.
The overall scalar includes the normalization of the initial ket. -/
theorem state_output (θ : ℝ) :
    ∃ z : ℂ, state (beta θ) (gamma θ) objective = z • expand (output (phase (2*θ))) := by
  have h : plus (Fin 6) = ((Real.sqrt 2 : ℂ)⁻¹ ^ 6) • expand (fun _ => 1) := by
    funext x
    simp [plus,expand]
  change ∃ z : ℂ, ((1 * step (π/2-θ) θ objective) * step (θ/2) (π-2*θ) objective) *ᵥ
    plus (Fin 6) = z • expand (output (phase (2*θ)))
  rw [Matrix.one_mul,h,Matrix.mulVec_smul,← Matrix.mulVec_mulVec,first_step,
    Matrix.mulVec_smul,second_step,smul_smul,smul_smul]
  exact ⟨_,rfl⟩

/-- Every suboptimal outcome has probability zero at the exact angles. -/
theorem supported {θ : ℝ} (h : cubic (cos (2*θ)) = 0) (x : Bits) (hx : objective x ≠ 5) :
    probability (beta θ) (gamma θ) objective x = 0 := by
  have hi : cell x ≠ 3 := by
    intro he
    apply hx
    rw [objective,cost_cell,he]
    norm_num [value]
  obtain ⟨z,hz⟩ := state_output θ
  rw [probability,hz,Pi.smul_apply,expand,output_vanish (factor_eq_zero h) _ hi]
  simp

/-- The signed experiment has mean exactly five. -/
theorem observe_five {θ : ℝ} (h : cubic (cos (2*θ)) = 0) :
    observe objective (beta θ) (gamma θ) objective = 5 := by
  let P := probability (beta θ) (gamma θ) objective
  have he (x : Bits) : P x * objective x = P x * 5 := by
    by_cases hx : objective x = 5
    · rw [hx]
    · rw [show P x = 0 from supported h x hx,zero_mul,zero_mul]
  change ∑ x, P x * objective x = 5
  rw [Finset.sum_congr rfl (fun x _ => he x),← Finset.sum_mul,
    show ∑ x, P x = 1 from probability_total _ _ _,one_mul]

/-- The same two-layer angle pair attains 5/6 in the path calculation. -/
theorem path_five_sixths {θ : ℝ} (h : cubic (cos (2*θ)) = 0) :
    pathValue (beta θ) (gamma θ) = 5/6 := by
  have he := observe_five h
  unfold objective at he
  rw [Signed.signed_mean (n := 3) (by decide : 2*2+2 ≤ 3+3)] at he
  norm_num at he
  linarith only [he]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six
