/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SquareGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The limiting inverse-square Green integral above dimension four

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ}


/-- A single dimension-dependent bound for every angular regularization. -/
theorem square_bound (hd : 5 ≤ d) (j : ℕ) :
    squareMean d j ≤ 1 + (4 * 3 ^ d + 1) / 256 := by
  have : NeZero d := ⟨by omega⟩
  let m := 2^j * d * 2 + 1
  have hm : 0 < m := Nat.succ_pos _
  have : NeZero m := ⟨hm.ne'⟩
  have hl : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hh := square_grid_upper (d:=d) (n:=m) (j:=j) (by omega) (Nat.lt_succ_self _)
  have hp : 1 ≤ (m:ℝ)^(d-4) := one_le_pow₀ hl
  have hu := le_of_mul_le_mul_left ((hh.trans hp).trans_eq (mul_one _).symm)
    (zero_lt_one.trans_le hp)
  linarith [latSum2_le hm hd]

/-- Monotonicity of the regularized inverse-square kernel. -/
theorem square_increasing [NeZero d] {z : Torus d} (hz : 0 < band z) :
    Monotone (fun j => smooth j z ^ 2) :=
  fun _ _ h => pow_le_pow_left₀ (smooth_nonneg _ _) (smooth_mono hz h) 2

/-- The limiting integral I₂,d exists as a finite real integral for d ≥ 5.
The estimate uses exact finite spectral sums and monotone convergence. -/
theorem square_integrable (hd : 5 ≤ d) :
    Integrable (fun z => (band z)⁻¹ ^ 2) (angular d) := by
  have : NeZero d := ⟨by omega⟩
  have hp := band_ae_pos d
  have hn : ∀ᵐ z ∂angular d, 0 ≤ (band z)⁻¹ ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
  refine ⟨((continuous_band d).measurable.inv.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  have ht : Tendsto
      (fun j => ∫⁻ z, ENNReal.ofReal (smooth j z ^ 2) ∂angular d) atTop
      (𝓝 (∫⁻ z, ENNReal.ofReal ((band z)⁻¹ ^ 2) ∂angular d)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun j => ((smooth_continuous d j).pow 2).measurable.ennreal_ofReal.aemeasurable) ?_ ?_
    · exact hp.mono (fun _ hz _ _ hij => ENNReal.ofReal_le_ofReal (square_increasing hz hij))
    · exact hp.mono (fun _ hz => ENNReal.tendsto_ofReal ((smooth_limit hz).pow 2))
  refine lt_of_le_of_lt (le_of_tendsto' ht ?_)
    (ENNReal.ofReal_lt_top (r := 1 + (4 * 3 ^ d + 1) / 256))
  intro j
  rw [← ofReal_integral_eq_lintegral_ofReal (smooth_sq_integrable d j)
    (Eventually.of_forall (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (square_bound hd j)

/-- The auxiliary averages increase to the second continuum moment. -/
theorem square_limit (hd : 5 ≤ d) :
    Tendsto (squareMean d) atTop (𝓝 (continuumSecond d)) := by
  have : NeZero d := ⟨by omega⟩
  exact integral_tendsto_of_tendsto_of_monotone (smooth_sq_integrable d) (square_integrable hd)
    ((band_ae_pos d).mono (fun _ hz => square_increasing hz))
    ((band_ae_pos d).mono (fun _ hz => (smooth_limit hz).pow 2))

/-- Each square average is bounded by its limit. -/
theorem square_le (hd : 5 ≤ d) (j : ℕ) : squareMean d j ≤ continuumSecond d := by
  have : NeZero d := ⟨by omega⟩
  exact ge_of_tendsto (square_limit hd) ((eventually_ge_atTop j).mono
    (fun _ h => square_monotone d h))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
