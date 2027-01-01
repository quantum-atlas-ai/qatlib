/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.SpectralMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Two Cauchy bounds and a finite-volume spectral estimate

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open ThetaSums

/-- The unweighted Cauchy inequality connects possible output
probability to the excited momentum mass. -/
theorem sum_le_mass (v : QState (V n d)) :
    modeSum v ^ 2 ≤ (n:ℝ)^d * excitation v := by
  have he := sum_mul_sq_le_sq_mul_sq (rest n d) (fun _ => (1:ℝ)) (mag v)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  have h := card_le_univ (rest n d)
  rw [volume] at h
  exact_mod_cast h

/-- A probability bounded below by p forces a definite decrease in
the magnitude of the original uniform coordinate. -/
theorem zero_mode_drop (w : V n d) {v : QState (V n d)} (hv : Normalized v)
    {p : ℝ} (hp : p ≤ ‖v w‖^2) (hn : 4 ≤ p*(n:ℝ)^d) :
    mag v 0 ≤ 1 - p/8 := by
  have h1 := mul_le_mul_of_nonneg_right hp (volume_pos n d).le
  have hx : p/4 ≤ excitation v := by
    apply le_of_mul_le_mul_left _ (volume_pos n d)
    linarith [mark_probability w hv,sum_le_mass v]
  nlinarith [mag_split hv,sq_nonneg (1-mag v 0)]

/-- The energy-weighted version involves the first inverse moment. -/
theorem sum_le_energy (v : QState (V n d)) :
    modeSum v ^ 2 ≤ ((n:ℝ)^d * latSum1 n d)*kinetic v := by
  have he := sum_mul_sq_le_sq_mul_sq (rest n d) (fun m => (Real.sqrt (energy m))⁻¹)
    (fun m => Real.sqrt (energy m)*mag v m)
  have hx : ∀ m ∈ rest n d,
      (Real.sqrt (energy m))⁻¹ * (Real.sqrt (energy m)*mag v m) = mag v m :=
    fun m hm => inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (rest_pos hm)).ne' _
  rw [sum_congr rfl hx] at he
  simp only [inv_pow,mul_pow,Real.sq_sqrt (energy_nonneg _)] at he
  rw [← mean_sum]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun m _ =>
    inv_nonneg.mpr (energy_nonneg m)))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun m _ _ =>
    mul_nonneg (energy_nonneg _) (sq_nonneg _))

/-- Every nonzero frequency has energy at least 16/n². -/
theorem mode_floor [NeZero d] {m : V n d} (hm : m ∈ rest n d) :
    16/(n:ℝ)^2 ≤ energy m := by
  have h : 1 ≤ (maxNorm n m : ℝ) := by
    exact_mod_cast maxNorm_pos_of_ne_zero (mem_erase.mp hm).1
  exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h (n:=2))).trans
    (dispersion_ge_maxNorm_sq (NeZero.pos n) m)

/-- A small kinetic budget forces concentration on the uniform mode. -/
theorem mass_le_energy [NeZero d] (v : QState (V n d)) :
    16/(n:ℝ)^2 * excitation v ≤ kinetic v := by
  rw [excitation,mul_sum]
  refine (sum_le_sum (s:=rest n d) (fun m hm =>
    mul_le_mul_of_nonneg_right (mode_floor hm) (sq_nonneg (mag v m)))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun m _ _ =>
    mul_nonneg (energy_nonneg _) (sq_nonneg _))

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
