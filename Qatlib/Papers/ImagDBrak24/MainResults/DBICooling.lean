/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.DBIMoments

@[expose] public section

/-!
# Cooling bounds for exact frozen-commutator rotation

Proposition 11 and Equations (95)–(101) of arXiv:2412.04554v2.
The estimate uses the spectral radius bound `L` and the actual
variance. It holds without a lower bound on the energy scale.
The subsequent step-size rule recovers the printed second-moment
denominator, with a separate division-free statement.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.DBICooling

open Filter
open scoped Asymptotics Topology
open Qatlib.Papers.ImagDBrak24.MainResults.DBIMoments

variable {ι : Type} [Fintype ι] {ψ : ι → ℂ} {lam : ι → ℝ} {L s : ℝ}

/-- A linear companion to the quadratic sinc bound on the positive half-line. -/
theorem sinc_linear {x : ℝ} (hx : 0 ≤ x) : 1 - Real.sinc x ≤ x / 2 := by
  by_cases h : x ≤ 3
  · nlinarith [sinc_error x]
  have hp : 0 < x := by linarith
  rw [Real.sinc_of_ne_zero hp.ne', sub_le_comm]
  apply (le_div_iff₀ hp).mpr
  nlinarith [Real.neg_one_le_sin x]

/-- Bounding the rotation frequency by the spectral radius also covers
a signed Hamiltonian and a stationary input. -/
theorem frequency_le (hψ : IsState ψ) (hL : 0 ≤ L) (hlam : ∀ i, |lam i| ≤ L) :
    Real.sqrt (energyVariance lam ψ) ≤ L := by
  obtain ⟨hv, hm⟩ := moment_bound hψ hlam
  exact (Real.sqrt_le_iff.mpr ⟨hL, hv.trans hm⟩)

/-- Both the size and the linear error of the squared sinc factor. -/
theorem sinc_bounds (x : ℝ) (hx : 0 ≤ x) :
    Real.sinc x ^ 2 ≤ 1 ∧ |Real.sinc x ^ 2 - 1| ≤ x := by
  have h : Real.sinc x ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one x) 2
  refine ⟨h, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  nlinarith [sinc_linear hx, sq_nonneg (Real.sinc x - 1)]

variable [DecidableEq ι]

/-- A global absolute remainder for the energy, in particular Equation (78).
The coefficient `4 L V` is at most the one in Equation (95). -/
theorem dbi_energy_remainder (hψ : IsState ψ) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hlam : ∀ i, |lam i| ≤ L) :
    let V := energyVariance lam ψ
    |expectedEnergy lam (dbiStep lam s ψ) - expectedEnergy lam ψ + 2 * s * V| ≤
      4 * s ^ 2 * L * V := by
  intro V
  let x := s * Real.sqrt V
  have hv : 0 ≤ V := energyVariance_nonneg lam hψ
  have hx : 0 ≤ x := by unfold x; positivity
  have hxL : x ≤ s * L := mul_le_mul_of_nonneg_left (frequency_le hψ hL hlam) hs
  have ha : |2 * s * (1 - Real.sinc (2 * x)) * V| ≤ 2 * s ^ 2 * L * V := by
    have h : 1 - Real.sinc (2 * x) ≤ s * L := by
      linarith [sinc_linear (show 0 ≤ 2 * x by positivity)]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.sinc_le_one _))) hv)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
      (show 0 ≤ 2 * s by positivity)) hv).trans_eq (by ring)
  have hb : |s ^ 2 * Real.sinc x ^ 2 * third lam ψ| ≤ 2 * s ^ 2 * L * V := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 2 * Real.sinc x ^ 2)]
    have h := mul_le_of_le_one_right (sq_nonneg s) (sinc_bounds x hx).1
    exact (mul_le_mul h (third_bound hψ hlam) (abs_nonneg _) (sq_nonneg _)).trans_eq (by
      unfold V; ring)
  rw [energy_change lam hψ]
  change |-2 * s * Real.sinc (2 * x) * V + s ^ 2 * Real.sinc x ^ 2 * third lam ψ + 2 * s * V| ≤ _
  rw [show -2 * s * Real.sinc (2 * x) * V + s ^ 2 * Real.sinc x ^ 2 * third lam ψ + 2 * s * V =
    2 * s * (1 - Real.sinc (2 * x)) * V + s ^ 2 * Real.sinc x ^ 2 * third lam ψ by ring]
  exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))

/-- Equation (95) for any finite spectrum in `[-L,L]`. -/
theorem second_moment_bound (hψ : IsState ψ) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hlam : ∀ i, |lam i| ≤ L) :
    expectedEnergy lam (dbiStep lam s ψ) - expectedEnergy lam ψ ≤
      -2 * s * energyVariance lam ψ + 4 * s ^ 2 * L * secondMoment lam ψ := by
  have hb := (abs_le.mp (dbi_energy_remainder hψ hs hL hlam)).2
  have hh := mul_le_mul_of_nonneg_left (moment_bound hψ hlam).1
    (show 0 ≤ 4 * s ^ 2 * L by positivity)
  linarith

/-- No division by the variance or second moment is required for cooling. -/
theorem dbi_cooling (hψ : IsState ψ) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hlam : ∀ i, |lam i| ≤ L) (hstep : 4 * s * L ≤ 1) :
    expectedEnergy lam (dbiStep lam s ψ) - expectedEnergy lam ψ ≤
      -s * energyVariance lam ψ := by
  have hb := (abs_le.mp (dbi_energy_remainder hψ hs hL hlam)).2
  have hh := mul_le_mul_of_nonneg_right hstep (mul_nonneg hs (energyVariance_nonneg lam hψ))
  linarith

/-- The source step-size condition in Proposition 11 implies Equation (79).
The assertion also holds at a zero denominator under totalized division. -/
theorem proposition11_cooling (hψ : IsState ψ) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hlam : ∀ i, |lam i| ≤ L)
    (hstep : s ≤ energyVariance lam ψ / (4 * L * secondMoment lam ψ)) :
    expectedEnergy lam (dbiStep lam s ψ) - expectedEnergy lam ψ ≤
      -s * energyVariance lam ψ := by
  have hm := (energyVariance_nonneg lam hψ).trans (moment_bound hψ hlam).1
  rcases (show 0 ≤ 4 * L * secondMoment lam ψ by positivity).eq_or_lt with h | h
  · rw [← h, div_zero] at hstep
    exact dbi_cooling hψ hs hL hlam (by rw [le_antisymm hs hstep |>.symm]; norm_num)
  have hb := second_moment_bound hψ hs hL hlam
  have hh := mul_le_mul_of_nonneg_left ((le_div_iff₀ h).mp hstep) hs
  linarith

end Qatlib.Papers.ImagDBrak24.MainResults.DBICooling
