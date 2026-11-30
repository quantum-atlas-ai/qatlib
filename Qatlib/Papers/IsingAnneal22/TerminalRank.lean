/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-!
# Terminal rank law for reciprocal-time Ising annealing

[YanSinitsyn2022], Eqs. (6)–(7), (11)–(13), use a reciprocal-time rank-one
driver and a truncated geometric terminal law for strictly ordered Ising
energies. We prove the normalization and rank dependence of that law and
both time limits of the schedule. The scattering solution that identifies
the law with limits of Schrödinger amplitudes is an explicit input.

[Paper](https://doi.org/10.1038/s41467-022-29887-0)
-/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace Qatlib.Papers.IsingAnneal22

/-- Dimensionless coupling `g/t` in Eq. (6). -/
noncomputable def driverStrength (g t : ℝ) : ℝ := g / t

/-- The uniform rank-one mixer in Eq. (7) has matrix entries `-g/(t * dimension)`. -/
noncomputable def driverEntry (dimension : ℕ) (g t : ℝ) : ℝ :=
  -driverStrength g t / dimension

/-- The mixer sends the vector with every coordinate one to `-g/t` times that vector. -/
theorem driver_row_sum {dimension : ℕ} (hdim : 0 < dimension) (g t : ℝ) :
    (∑ _ : Fin dimension, driverEntry dimension g t) = -driverStrength g t := by
  have hD : (dimension : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdim)
  simp only [driverEntry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hD]

/-- The coupling strictly decreases along the positive time axis. -/
theorem driver_strength_decreasing {g : ℝ} (hg : 0 < g) :
    StrictAntiOn (driverStrength g) (Set.Ioi 0) := by
  intro s hs t _ hst
  exact div_lt_div_of_pos_left hg hs hst

/-- At positive coupling, the inverse-time driver diverges at the initial endpoint. -/
theorem driver_strength_initial {g : ℝ} (hg : 0 < g) :
    Tendsto (driverStrength g) (𝓝[>] (0 : ℝ)) atTop := by
  change Tendsto (fun t : ℝ => g / t) (𝓝[>] 0) atTop
  simpa only [div_eq_mul_inv] using
    Filter.Tendsto.pos_mul_atTop hg tendsto_const_nhds
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

/-- The driver vanishes at the asymptotic measurement endpoint. -/
theorem driver_strength_terminal (g : ℝ) :
    Tendsto (driverStrength g) atTop (𝓝 (0 : ℝ)) := by
  change Tendsto (fun t : ℝ => g / t) atTop (𝓝 0)
  simpa only [div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul g

/-- The common ratio in Eq. (12), where dimension is the number of spin configurations. -/
noncomputable def rankRatio (dimension : ℕ) (g : ℝ) : ℝ :=
  Real.exp (- (2 * Real.pi * g) / dimension)

/-- Positive physical coupling and a nonzero configuration count put the ratio in `(0,1)`. -/
theorem rank_ratio_mem {dimension : ℕ} (hdim : 0 < dimension) {g : ℝ} (hg : 0 < g) :
    rankRatio dimension g ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  exact div_neg_of_neg_of_pos
    (neg_lt_zero.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hg)) (by exact_mod_cast hdim)

/-- Probability at energy rank `n` in the nondegenerate formula (12). -/
noncomputable def rankProbability {dimension : ℕ} (g : ℝ) (n : Fin dimension) : ℝ :=
  rankRatio dimension g ^ n.val * (1 - rankRatio dimension g) /
    (1 - rankRatio dimension g ^ dimension)

/-- The analytic rank probabilities are positive on all configurations and sum to one. -/
theorem rank_law_normalized {dimension : ℕ} (hdim : 0 < dimension)
    {g : ℝ} (hg : 0 < g) :
    (∀ n : Fin dimension, 0 < rankProbability g n) ∧
      (∑ n : Fin dimension, rankProbability g n) = 1 := by
  have hp := rank_ratio_mem hdim hg
  have hpow : rankRatio dimension g ^ dimension < 1 :=
    pow_lt_one₀ hp.1.le hp.2 (Nat.ne_of_gt hdim)
  have hden := sub_pos.mpr hpow
  refine ⟨fun n => div_pos (mul_pos (pow_pos hp.1 _) (sub_pos.mpr hp.2)) hden, ?_⟩
  simp only [rankProbability]
  rw [← Finset.sum_div, ← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun i => rankRatio dimension g ^ i) dimension,
    geom_sum_mul_neg, div_self hden.ne']

/-- The terminal probability decreases strictly with Ising energy rank. -/
theorem rank_probability_decreasing {dimension : ℕ} (hdim : 0 < dimension)
    {g : ℝ} (hg : 0 < g) : StrictAnti (@rankProbability dimension g) := by
  intro i j hij
  have hp := rank_ratio_mem hdim hg
  have hden := sub_pos.mpr (pow_lt_one₀ hp.1.le hp.2 (Nat.ne_of_gt hdim))
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hp.1 hp.2 hij)
      (sub_pos.mpr hp.2)) hden

/-- At rank zero the numerator reduces to `1 - p` as in Eq. (13). -/
theorem ground_probability {dimension : ℕ} [NeZero dimension] (g : ℝ) :
    rankProbability g (0 : Fin dimension) =
      (1 - rankRatio dimension g) / (1 - rankRatio dimension g ^ dimension) := by
  simp [rankProbability]

/-- Transfer the scattering-law premise for the rank-one protocol to the measured ground state.
The premise represents the long-time probabilities of the solution with the specified initial
state in Eq. (11). -/
theorem ground_probability_limit {dimension : ℕ} [NeZero dimension]
    (g : ℝ) (energy : Fin dimension → ℝ) (hordered : StrictMono energy)
    (population : ℝ → Fin dimension → ℝ)
    (hscattering : StrictMono energy →
      ∀ n, Tendsto (fun t => population t n) atTop (𝓝 (rankProbability g n))) :
    Tendsto (fun t => population t 0) atTop
      (𝓝 ((1 - rankRatio dimension g) / (1 - rankRatio dimension g ^ dimension))) := by
  rw [← ground_probability g]
  exact hscattering hordered 0

end Qatlib.Papers.IsingAnneal22
