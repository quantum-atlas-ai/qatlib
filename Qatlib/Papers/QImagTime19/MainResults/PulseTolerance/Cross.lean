/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PulseTolerance.Score
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A uniform bound on the input of the numerical gate optimizer
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PulseTolerance

open Matrix LocalSupport LocalFilter FilterScale
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.LocalSolver
  (score cross gate density normalizer normalizer_pos normalizer_eq error_sq inverse_bound)

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {H ρ σ : Matrix D D ℂ} {τ η : ℝ} {U : Matrix.unitaryGroup D ℂ}

variable {ι E : Type} [Fintype ι] [Fintype E] [DecidableEq ι] [DecidableEq E] [Nonempty ι]
    {ψ : State ι}

private theorem half : Real.exp (1/2) ≤ 2 := by
  have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  norm_num at h
  exact h

omit [Nonempty D] in
theorem true_score (e : ι ≃ E × D) (hH : ‖lift e H‖ ≤ 1)
    (ht : |τ| ≤ 1/2) (hψ : ‖ψ‖ = 1) (V : Matrix.unitaryGroup D ℂ) :
    score H τ (density e ψ) V ≤ 2 := by
  have hn := normalizer_pos e H τ hψ
  have hv : score H τ (density e ψ) V / normalizer H τ (density e ψ) ≤ 1 := by
    have hh := error_sq e H τ hψ V
    linarith only [hh,sq_nonneg ‖imaginaryStep (lift e H) τ ψ - act (lift e V.val) ψ‖]
  rw [div_le_iff₀ hn,one_mul,normalizer_eq] at hv
  have hm : ‖act (filterOp (lift e H) τ) ψ‖ ≤ ‖filterOp (lift e H) τ‖ * ‖ψ‖ :=
    Matrix.l2_opNorm_mulVec _ _
  rw [hψ,mul_one] at hm
  exact hv.trans (hm.trans ((filter_norm hH ht).trans half))

/-- The estimated readout may be indefinite. A trace-norm bound on the
cross matrix still follows by comparing the optimal measured score to
the score of that gate on the true state. -/
theorem cross_bound (e : ι ≃ E × D) (hH : ‖lift e H‖ ≤ 1)
    (ht : |τ| ≤ 1/2) (hψ : ‖ψ‖ = 1) (hρ : traceDist ρ (density e ψ) ≤ 1) :
    (cross H τ ρ).traceNorm ≤ 4 := by
  have hh := LocalSolver.block_norm e (e (Classical.arbitrary ι)).1 (lift e H)
  rw [LocalSolver.block_lift] at hh
  have hf := (filter_norm (hh.trans hH) ht).trans half
  let V := gate H τ ρ
  have he := (abs_le.mp (LocalSolver.score_stability H τ ρ (density e ψ) V)).2
  rw [←LocalSolver.gate_score]
  change score H τ ρ V ≤ 4
  linarith only [he,mul_le_mul_of_nonneg_right hρ (norm_nonneg (filterOp H τ)),hf,
    true_score e hH ht hψ V]

end Qatlib.Papers.QImagTime19.MainResults.PulseTolerance
