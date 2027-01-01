/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PulseTolerance.Cross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A finite local score tolerance controls normalized one-step error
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

theorem excess (e : ι ≃ E × D) (hH : ‖lift e H‖ ≤ 1)
    (ht : |τ| ≤ 1/2) (hψ : ‖ψ‖ = 1)
    (hη : 0 ≤ η) (hρ : traceDist ρ (density e ψ) ≤ η/2)
    (hu : Near (cross H τ ρ) U (η/2))
    {V : Matrix ι ι ℂ} (hV : LocalUnitary e V) :
    ‖imaginaryStep (lift e H) τ ψ - act (lift e U.val) ψ‖ ≤
      ‖imaginaryStep (lift e H) τ ψ - act V ψ‖ + 2 * Real.sqrt (Real.exp 1 * η) := by
  obtain ⟨A,ha,rfl⟩ := hV
  let W : Matrix.unitaryGroup D ℂ := ⟨A,ha⟩
  have hh := LocalSolver.block_norm e (e (Classical.arbitrary ι)).1 (lift e H)
  rw [LocalSolver.block_lift] at hh
  have hp := normalizer_pos e H τ hψ
  have hx := inverse_bound hH ht hψ
  rw [← normalizer_eq] at hx
  have hc : score H τ (density e ψ) W / normalizer H τ (density e ψ) -
      score H τ (density e ψ) U / normalizer H τ (density e ψ) ≤ 2 * Real.exp 1 * η := by
    rw [←sub_div, div_le_iff₀ hp]
    refine (gap (hh.trans hH) ht hη hρ hu W).trans ?_
    rw [show Real.exp 1 = Real.exp (1/2) * Real.exp (1/2) from by
      rw [←Real.exp_add]; norm_num]
    linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * η * Real.exp (1/2))]
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ Real.exp 1 * η),
    error_sq e H τ hψ,error_sq e H τ hψ W]
  linarith only [hc,show 0 ≤ 2 * ‖imaginaryStep (lift e H) τ ψ - act (lift e A) ψ‖ *
    (2 * Real.sqrt (Real.exp 1 * η)) by positivity]

end Qatlib.Papers.QImagTime19.MainResults.PulseTolerance
