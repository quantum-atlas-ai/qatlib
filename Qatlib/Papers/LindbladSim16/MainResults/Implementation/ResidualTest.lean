/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResidualGram
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A norm and orthogonality test for every normalized input vector

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
variable {U P : Matrix H H ℂ} {V Y Z : Matrix H I ℂ} {c : ℝ} {n : ℕ}


namespace Indication

/-- Evaluate a cross Gram on a unit data vector. -/
theorem scalar_inner {z : ℂ} (h : Yᴴ * Z = z • (1 : Matrix I I ℂ)) {x : QState I}
    (hx : Normalized x) : Inner (Y *ᵥ x) (Z *ᵥ x) = z := by
  rw [inner_mulVec_left_rect,Matrix.mulVec_mulVec,h,Matrix.smul_mulVec,Matrix.one_mulVec]
  have h₁ := (normalized_iff_inner_self x).mp hx
  calc
    _ = z * Inner x x := by
      rw [inner_apply,inner_apply,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply,smul_eq_mul]
      ring
    _ = z := by rw [h₁,mul_one]

/-- Exact normalization and overlap for the two residuals when the target Gram equals 2I.
All four values are independent of the input vector. -/
theorem lengths (h : Prepared U V Z P)
    (hg : Zᴴ * Z = (2:ℂ) • (1 : Matrix I I ℂ)) {x : QState I} (hx : Normalized x) :
    let B := leftover (U*V) Z
    let W := companion U V Z
    Inner (Z *ᵥ x) (Z *ᵥ x) = 2 ∧ Inner (B *ᵥ x) (B *ᵥ x) = 2/3 ∧
      Inner (W *ᵥ x) (W *ᵥ x) = 5/3 ∧ root * Inner (V *ᵥ x) (W *ᵥ x) = 1 := by
  intro B W
  have hb : Bᴴ * B = (2/3:ℂ) • (1 : Matrix I I ℂ) := by
    apply smul_right_injective _ (by norm_num : (3:ℂ) ≠ 0)
    dsimp only
    have hh := leftover_gram h
    change (3:ℂ) • (Bᴴ * B) = _ at hh
    rw [hh,hg]
    module
  have hw : Wᴴ * W = (5/3:ℂ) • (1 : Matrix I I ℂ) := by
    apply smul_right_injective _ (by norm_num : (3:ℂ) ≠ 0)
    dsimp only
    have hh := companion_gram h
    change (3:ℂ) • (Wᴴ * W) = _ at hh
    rw [hh,hg]
    module
  have ho : Vᴴ * W = root⁻¹ • (1 : Matrix I I ℂ) := by
    apply smul_right_injective _ root_ne
    dsimp only
    rw [smul_inv_smul₀ root_ne,show root • (Vᴴ * W) = _ from overlap h,hg]
    module
  refine ⟨scalar_inner hg hx,scalar_inner hb hx,scalar_inner hw hx,?_⟩
  rw [scalar_inner ho hx,mul_inv_cancel₀ root_ne]

/-- The equations alone determine the vectors uniquely. -/
theorem unique_vectors (h : Prepared U V Z P) (x : QState I) (b w : QState H)
    (hb : U *ᵥ (V *ᵥ x) = (1/2:ℂ) • (Z *ᵥ x) + (root/2) • b)
    (hw : U *ᵥ w = (root/2) • (Z *ᵥ x) - (1/2:ℂ) • b) :
    b = leftover (U*V) Z *ᵥ x ∧ w = companion U V Z *ᵥ x := by
  have hb' := congrArg (fun M => M *ᵥ x) (equations h).1
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec] at hb'
  have he := smul_right_injective _ (div_ne_zero root_ne (by norm_num : (2:ℂ) ≠ 0))
    (add_left_cancel (hb.symm.trans hb'))
  subst b
  have hw' := congrArg (fun M => M *ᵥ x) (equations h).2.2
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec] at hw'
  have hu := congrArg (fun v => Uᴴ *ᵥ v) (hw.trans hw'.symm)
  exact ⟨rfl,by simpa only [Matrix.mulVec_mulVec,←Matrix.mul_assoc,show Uᴴ*U = 1 from h.unitary.1,
    Matrix.one_mul,Matrix.one_mulVec] using hu⟩

end Indication

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
