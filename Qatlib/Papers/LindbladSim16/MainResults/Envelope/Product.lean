/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Envelope.Leading
public import Qatlib.Papers.LindbladSim16.MainResults.Envelope.Second

@[expose] public section

/-!
# Tuned Kraus product error through inverse-square order
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Envelope

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D m q r : ℕ} {t : ℝ} {ρ : Operator D}

open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable (L : Lists D m q)

/-- The geometric bound has the leading term of Eq. (80).
Unlike the bound in Eq. (79), this one includes the higher powers. -/
theorem tuned (hS : 0 < L.scale) (hr : 0 < r) :
    let x := L.duration r * L.scale
    0 ≤ (1+x^2)^r - 1 - (Real.log 2)^2/r ∧
    (1+x^2)^r - 1 - (Real.log 2)^2/r ≤
      (20 + (3/2)^4 * Real.exp ((3/2)^2)) / (r:ℝ)^2 := by
  intro x
  have h : 0 ≤ x := mul_nonneg (L.duration_pos hS hr).le hS.le
  have hv := leading L hS hr
  have hb := geometric_rate_second hr h (scaled_length L hS hr).2
  dsimp only at hv
  change 0 ≤ r*x^2 - (Real.log 2)^2/r ∧ r*x^2 - (Real.log 2)^2/r ≤ _ at hv
  constructor
  · have ha := one_add_mul_le_pow (a := x^2) (by linarith only [sq_nonneg x]) r
    linarith only [ha,hv.1]
  · rw [add_div]
    linarith only [hv.2,hb]

/-- The corrected tuned upper bound. -/
def ceiling (r : ℕ) : ℝ :=
  (Real.log 2)^2/r + (20 + (3/2)^4 * Real.exp ((3/2)^2)) / (r:ℝ)^2

theorem geometric_cap (hS : 0 < L.scale) (hr : 0 < r) :
    (1+(L.duration r * L.spec.size)^2)^r - 1 ≤ ceiling r := by
  have hp := (L.duration_pos hS hr).le
  have hb := (tuned L hS hr).2
  have hs := pow_le_pow_left₀ (mul_nonneg hp L.spec.size_nonneg)
    (mul_le_mul_of_nonneg_left L.size_bound hp) 2
  have hm := pow_le_pow_left₀ (show 0 ≤ 1+(L.duration r * L.spec.size)^2 by positivity)
    (add_le_add_right hs 1) r
  unfold ceiling
  linarith only [hb,hm]

/-- The original Kraus words have Gram defect at most the corrected
envelope. The same coefficient controls the full diamond error. -/
theorem product (hS : 0 < L.scale) (hr : 0 < r) :
    ‖errorGram (L.spec.kraus (L.duration r)) r‖ ≤ ceiling r ∧
    finiteDiamondNorm (L.spec.step (L.duration r) ^ r -
      L.spec.flow (r * L.duration r)
        (mul_nonneg (Nat.cast_nonneg r) (L.duration_pos hS hr).le)) ≤
      ENNReal.ofReal (2 * ceiling r) := by
  have ht := (L.duration_pos hS hr).le
  have hb := geometric_cap L hS hr
  exact ⟨(L.spec.product_defect ht r).trans hb,(L.spec.power_diamond ht r).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb zero_le_two))⟩

end Qatlib.Papers.LindbladSim16.MainResults.Envelope
