/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Integral convergence of all powers above the critical dimension

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

open MeasureTheory

/-- The inverse powers of the dispersion are nonnegative, including the
zero-inverse convention at the single singular point. -/
theorem inverse_band_nonneg (p : ℕ) (z : Torus d) : 0 ≤ (band z)⁻¹ ^ p :=
  pow_nonneg (inv_nonneg.mpr (band_range z).1) _

/-- Pointwise monotonicity at positive dispersion. -/
theorem smooth_power_mono [NeZero d] {z : Torus d} (hz : 0 < band z) (p : ℕ) :
    Monotone (fun j => smooth j z ^ p) :=
  fun _ _ h => pow_le_pow_left₀ (smooth_nonneg _ _) (smooth_mono hz h) p

/-- The integrals in (35) are finite when the dimension exceeds twice
the order. The proof uses exact quadrature to bound the monotone limit. -/
theorem power_integrable (hp : 0 < p) (hd : 2*p < d) :
    Integrable (fun z => (band z)⁻¹ ^ p) (angular d) := by
  have : NeZero d := ⟨by omega⟩
  have ha := band_ae_pos d
  have hn : ∀ᵐ z ∂angular d, 0 ≤ (band z)⁻¹ ^ p := Eventually.of_forall (inverse_band_nonneg p)
  refine ⟨((continuous_band d).measurable.inv.pow_const p).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  have ht : Tendsto
      (fun j => ∫⁻ z, ENNReal.ofReal (smooth j z ^ p) ∂angular d) atTop
      (𝓝 (∫⁻ z, ENNReal.ofReal ((band z)⁻¹ ^ p) ∂angular d)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun j => ((smooth_continuous d j).pow p).measurable.ennreal_ofReal.aemeasurable) ?_ ?_
    · exact ha.mono (fun _ hz _ _ hij => ENNReal.ofReal_le_ofReal (smooth_power_mono hz p hij))
    · exact ha.mono (fun _ hz => ENNReal.tendsto_ofReal ((smooth_limit hz).pow p))
  refine lt_of_le_of_lt (le_of_tendsto' ht ?_)
    (ENNReal.ofReal_lt_top (r := powerMean d p 0 + 2*powerBudget d p))
  intro j
  rw [← ofReal_integral_eq_lintegral_ofReal (smooth_power_integrable d p j)
    (Eventually.of_forall (fun _ => pow_nonneg (smooth_nonneg _ _) _))]
  exact ENNReal.ofReal_le_ofReal (powerMean_bound hp hd j)

/-- Convergence to the genuine angular integral, with its normalized measure. -/
theorem powerMean_limit (hp : 0 < p) (hd : 2*p < d) :
    Tendsto (powerMean d p) atTop (𝓝 (powerIntegral d p)) := by
  have : NeZero d := ⟨by omega⟩
  exact integral_tendsto_of_tendsto_of_monotone (smooth_power_integrable d p)
    (power_integrable hp hd) ((band_ae_pos d).mono (fun _ hz => smooth_power_mono hz p))
    ((band_ae_pos d).mono (fun _ hz => (smooth_limit hz).pow p))

/-- Remainder from quadrature scale j to the continuum. -/
theorem powerMean_tail (hp : 0 < p) (hd : 2*p < d) (j : ℕ) :
    (cutoff (d*p) j : ℝ)^(d-2*p) * (powerIntegral d p - powerMean d p j) ≤
      2*powerBudget d p := by
  have h := ((powerMean_limit hp hd).sub_const (powerMean d p j)).const_mul
    ((cutoff (d*p) j : ℝ)^(d-2*p))
  refine le_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop j] with i hi
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact power_increments hp hd r j

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
