/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Spread.Parity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Squared distance to a uniform readout using only the second moment
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Spread

variable {n : ℕ}
open scoped BigOperators
open Readout Physical GridBound

variable {D m k : ℕ} {A : E3Instance n}

/-- Expectation with respect to a uniform assignment, with the same
normalization as the initial quantum state. -/
theorem average (f : Basis n → ℝ) :
    (∑ x, f x * ((2:ℝ)^n)⁻¹) = 𝔼 x, f x := by
  rw [Fintype.expect_eq_sum_div_card,show Fintype.card (Basis n) = 2^n by simp [Basis],
    div_eq_mul_inv,← Finset.sum_mul]
  push_cast
  rfl

/-- Initial amplitude displacement for a phase γ, before the mixer. -/
def offset (A : E3Instance n) (γ : ℝ) (x : Basis n) :=
  (phaseAmp A γ x - 1) * plusAmp n

/-- Use the chord bound on each phase, rather than a worst-case bound on
the whole cost register. -/
theorem point_bound (A : E3Instance n) (γ : ℝ) (x : Basis n) :
    Complex.normSq (offset A γ x) ≤
      (γ^2 / 4 * score A x ^ 2) * ((2:ℝ)^n)⁻¹ := by
  rw [offset,map_mul,plusNorm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(γ * A.objectiveValue x))
  rw [phaseAmp,show -(Complex.I * (γ:ℂ)) * (A.objectiveValue x : ℂ) =
    Complex.I * ((-(γ * A.objectiveValue x) : ℝ) : ℂ) by push_cast; ring,
    Complex.normSq_eq_norm_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  rw [Real.norm_eq_abs,sq_abs,centered]
  ring

/-- Squared distance between the output states at γ and zero, independent
of the number of variables or the pattern of occurrence. -/
theorem distance (A : E3Instance n) (γ β : ℝ) :
    ∑ x, Complex.normSq (qaoaAmp A γ β x - qaoaAmp A 0 β x) ≤
      (γ^2 / 4) * A.numEquations := by
  have h (x : Basis n) : qaoaAmp A γ β x - qaoaAmp A 0 β x =
      ∑ w, mixAmp β x w * offset A γ w := by
    rw [qaoaAmp,qaoaAmp,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [offset,show phaseAmp A 0 w = 1 by simp [phaseAmp]]
    ring
  simp_rw [h]
  rw [normPreserved _ (mixOrth β)]
  refine (Finset.sum_le_sum (fun x _ => point_bound A γ x)).trans_eq ?_
  rw [average,← Finset.mul_expect,second]

end Qatlib.Papers.QAOABddOcc14.MainResults.Spread
