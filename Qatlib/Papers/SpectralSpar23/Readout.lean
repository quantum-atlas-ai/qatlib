/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Discrete.Spectra.WeightedEnergy.Forms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spectral sparsification and Laplacian readout

In [ApersDeWolf23], Sections 2.3 and 7.2, spectral approximation transfers
all cuts and controls the error of the solution obtained from a sparsifier.
For real potentials, a scaled polarization argument gives the same seminorm
bound as Claim 11, including singular Laplacians. The two systems are supplied
with exact solutions to the same right-hand side in bilinear form.

The [locked paper](https://arxiv.org/pdf/1911.07306v4) constructs the sparsifier
from weighted adjacency-list access. The query and time costs of generating the
sparsifier and numerically solving the reduced system are separate inputs here.
-/

open Qatlib.Foundations.WeightedEnergy.Forms

namespace Qatlib.Papers.SpectralSpar23.Readout

variable {V E F K : Type*} [Fintype E] [Fintype F] [Fintype K]

/-- Multiplicative spectral comparison for all real potentials. -/
def SpectralApprox (G : Network V E) (H : Network V F) (ε : ℝ) : Prop :=
  ∀ x, (1 - ε) * G.energy x ≤ H.energy x ∧ H.energy x ≤ (1 + ε) * G.energy x

/-- Consecutive spectral approximations multiply the respective lower and upper factors. -/
theorem spectral_factors_compose (G : Network V E) (H : Network V F) (J : Network V K)
    {ε δ : ℝ} (hδ : 0 ≤ δ) (hδOne : δ ≤ 1)
    (hGH : SpectralApprox G H ε) (hHJ : SpectralApprox H J δ) (x : V → ℝ) :
    (1 - ε) * (1 - δ) * G.energy x ≤ J.energy x ∧
      J.energy x ≤ (1 + ε) * (1 + δ) * G.energy x := by
  have hlo := mul_le_mul_of_nonneg_left (hGH x).1 (sub_nonneg.mpr hδOne)
  have hhi := mul_le_mul_of_nonneg_left (hGH x).2 (add_nonneg zero_le_one hδ)
  constructor
  · calc
      _ = (1 - δ) * ((1 - ε) * G.energy x) := by ring
      _ ≤ (1 - δ) * H.energy x := hlo
      _ ≤ _ := (hHJ x).1
  · calc
      _ ≤ (1 + δ) * H.energy x := (hHJ x).2
      _ ≤ (1 + δ) * ((1 + ε) * G.energy x) := hhi
      _ = _ := by ring

/-- A single symmetric error bound for the composite comparison. -/
theorem spectral_approx_compose (G : Network V E) (H : Network V F) (J : Network V K)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδOne : δ ≤ 1)
    (hGH : SpectralApprox G H ε) (hHJ : SpectralApprox H J δ) :
    SpectralApprox G J (ε + δ + ε * δ) := by
  intro x
  obtain ⟨hlo, hhi⟩ := spectral_factors_compose G H J hδ hδOne hGH hHJ x
  constructor
  · apply le_trans _ hlo
    apply mul_le_mul_of_nonneg_right _ (G.energy_nonneg x)
    nlinarith only [mul_nonneg hε hδ]
  · convert hhi using 1
    ring

/-- Spectral comparison gives the cut sparsifier guarantee simultaneously on all shores. -/
theorem cut_bounds (G : Network V E) (H : Network V F) {ε : ℝ}
    (hs : SpectralApprox G H ε) (shore : V → Bool) :
    (1 - ε) * G.cutWeight shore ≤ H.cutWeight shore ∧
      H.cutWeight shore ≤ (1 + ε) * G.cutWeight shore := by
  simpa only [Network.cutWeight_eq_energy] using hs (indicator shore)

/-- Unscaled polarization bounds the bilinear perturbation by the sum of the two energies. -/
private theorem form_diff_polarized (G : Network V E) (H : Network V F) {ε : ℝ}
    (hs : SpectralApprox G H ε) (x y : V → ℝ) :
    |H.form x y - G.form x y| ≤ ε * (G.energy x + G.energy y) / 2 := by
  obtain ⟨hpl, hpu⟩ := hs (x + y)
  obtain ⟨hml, hmu⟩ := hs (x - y)
  have hpG := G.energy_polarize x y
  have hpH := H.energy_polarize x y
  have hpar := congrArg (fun t => ε * t) (G.energy_parallelogram x y)
  apply abs_le.mpr
  constructor <;> nlinarith only [hpl, hpu, hml, hmu, hpG, hpH, hpar]

/-- A spectral comparison controls the bilinear error by the product of the original
Laplacian seminorms, including potentials in the common kernel. -/
theorem form_diff_bound (G : Network V E) (H : Network V F) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : SpectralApprox G H ε) (x y : V → ℝ) :
    |H.form x y - G.form x y| ≤ ε * G.energyNorm x * G.energyNorm y := by
  let a := G.energyNorm x
  let b := G.energyNorm y
  have ha : 0 ≤ a := G.energyNorm_nonneg x
  have hb : 0 ≤ b := G.energyNorm_nonneg y
  have hzero (u v : V → ℝ) (hu : G.energyNorm u = 0) : H.form u v = G.form u v := by
    have hz : G.energy u = 0 := by rw [← G.energyNorm_sq, hu, zero_pow (by decide)]
    have hz' : H.energy u = 0 := by
      have hu' := (hs u).2
      rw [hz, mul_zero] at hu'
      exact le_antisymm hu' (H.energy_nonneg u)
    rw [G.form_eq_zero_of_energy_eq_zero u v hz, H.form_eq_zero_of_energy_eq_zero u v hz']
  change |H.form x y - G.form x y| ≤ ε * a * b
  rcases ha.eq_or_lt with ha0 | ha0
  · rw [hzero x y ha0.symm, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hε ha) hb
  rcases hb.eq_or_lt with hb0 | hb0
  · rw [H.form_comm x y, G.form_comm x y, hzero y x hb0.symm, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hε ha) hb
  have hab : 0 < b * a := mul_pos hb0 ha0
  apply le_of_mul_le_mul_left _ hab
  calc
    b * a * |H.form x y - G.form x y| =
        |H.form (fun i => b * x i) (fun i => a * y i) -
          G.form (fun i => b * x i) (fun i => a * y i)| := by
      rw [H.form_scale, G.form_scale, ← mul_sub, abs_mul, abs_of_pos hab]
    _ ≤ ε * (G.energy (fun i => b * x i) + G.energy (fun i => a * y i)) / 2 :=
      form_diff_polarized G H hs _ _
    _ = b * a * (ε * a * b) := by
      rw [G.energy_scale, G.energy_scale, ← G.energyNorm_sq x, ← G.energyNorm_sq y]
      change ε * (b ^ 2 * a ^ 2 + a ^ 2 * b ^ 2) / 2 = _
      ring

/-- A solution of the Laplacian system in weak form, tested against every potential. -/
def Solves (G : Network V E) (rhs : (V → ℝ) → ℝ) (x : V → ℝ) : Prop :=
  ∀ z, G.form x z = rhs z

/-- Claim 11 of [ApersDeWolf23] for real potentials: solving the same system on a spectral
sparsifier incurs at most twice its relative error in the original Laplacian seminorm. -/
theorem solve_energy_error (G : Network V E) (H : Network V F) {ε : ℝ}
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2) (hs : SpectralApprox G H ε)
    (rhs : (V → ℝ) → ℝ) (x y : V → ℝ) (hx : Solves G rhs x) (hy : Solves H rhs y) :
    G.energyNorm (y - x) ≤ 2 * ε * G.energyNorm x := by
  let d := y - x
  let b := G.energyNorm d
  let a := G.energyNorm x
  have hb : 0 ≤ b := G.energyNorm_nonneg d
  have ha : 0 ≤ a := G.energyNorm_nonneg x
  change b ≤ 2 * ε * a
  rcases hb.eq_or_lt with hzero | hb0
  · rw [← hzero]
    exact mul_nonneg (mul_nonneg zero_le_two hε) ha
  have hd : H.energy d = G.form x d - H.form x d := by
    change H.form (y - x) d = _
    rw [H.form_sub_left, hy d, hx d]
  have hlow := (hs d).1
  rw [← G.energyNorm_sq, hd] at hlow
  have hdiff := form_diff_bound G H hε hs x d
  have hdiff' : G.form x d - H.form x d ≤ ε * a * b :=
    (le_abs_self _).trans (by simpa only [abs_sub_comm] using hdiff)
  have hsquared : (1 - ε) * b ^ 2 ≤ ε * a * b := hlow.trans hdiff'
  have hlin : (1 - ε) * b ≤ ε * a := by
    apply le_of_mul_le_mul_right _ hb0
    simpa only [pow_two, mul_assoc] using hsquared
  nlinarith only [hlin, mul_nonneg (sub_nonneg.mpr hhalf) hb]

/-- In the precision regime of Theorem 3, the sparse classical solve term is bounded by
the leading sparsification term, with logarithmic overhead handled separately. -/
theorem sparse_solve_term_le (n m ε : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m) (hε : 0 < ε)
    (hregime : n ≤ m * ε ^ 2) : n / ε ^ 2 ≤ Real.sqrt (m * n) / ε := by
  have hs : n ≤ ε * Real.sqrt (m * n) := by
    apply (sq_le_sq₀ hn (mul_nonneg hε.le (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hm hn)]
    nlinarith only [mul_le_mul_of_nonneg_right hregime hn]
  rw [pow_two, ← div_div]
  apply (div_le_div_iff_of_pos_right hε).mpr
  apply (div_le_iff₀ hε).mpr
  simpa only [mul_comm (Real.sqrt (m * n))] using hs

end Qatlib.Papers.SpectralSpar23.Readout
