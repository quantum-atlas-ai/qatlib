/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.SpectralResponse
public import Qatlib.Papers.ImagDBrak24.MainResults.SpectralEnergyBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-step energy and fidelity estimates for DB-QITE

Theorems 1 and 16 of [GluzaEtAl2024ImagDBrak] compare the energy drop to
twice the initial variance times the step size. A spectral secant about
the mean gives a uniform quadratic remainder proportional to that same
variance. The secant about zero instead gives the ground-state probability
gain, including its dependence on the initial probability.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {lam : ι → ℝ} {ψ : ι → ℂ}
  {s l L : ℝ}

omit [DecidableEq ι] in
/-- The mass of each individual spectral coordinate is at most one. -/
theorem weight_le_one (hψ : IsState ψ) (i : ι) : weight ψ i ≤ 1 :=
  (Finset.single_le_sum (f := weight ψ) (fun j _ => Complex.normSq_nonneg (ψ j))
    (Finset.mem_univ i)).trans_eq hψ

omit [DecidableEq ι] in
/-- The mean energy lies in the spectral interval. -/
theorem expectedEnergy_mem (hψ : IsState ψ) (hlam : ∀ i, lam i ∈ Set.Icc l L) :
    expectedEnergy lam ψ ∈ Set.Icc l L := by
  have hm : ∑ i, Complex.normSq (ψ i) = 1 := hψ
  have hlo := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (hlam i).1 (Complex.normSq_nonneg (ψ i)))
  have hhi := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (hlam i).2 (Complex.normSq_nonneg (ψ i)))
  rw [← Finset.mul_sum, hm, mul_one] at hlo hhi
  exact ⟨hlo, hhi⟩

omit [DecidableEq ι] in
/-- The energy variance equals the weighted sum of squared deviations. -/
theorem energyVariance_centered (lam : ι → ℝ) (hψ : IsState ψ) :
    energyVariance lam ψ = ∑ i, (lam i - expectedEnergy lam ψ)^2 * weight ψ i := by
  let E := expectedEnergy lam ψ
  have hm : ∑ i, weight ψ i = 1 := hψ
  have h (i : ι) : (lam i - E)^2 * weight ψ i =
      lam i ^ 2 * weight ψ i - 2 * E * (lam i * weight ψ i) + E^2 * weight ψ i := by ring
  change energyVariance lam ψ = ∑ i, (lam i - E)^2 * weight ψ i
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hm, energyVariance, secondMoment]
  unfold E expectedEnergy
  ring

omit [DecidableEq ι] in
/-- Nonnegativity of the variance needs no lower bound on the spectrum. -/
theorem energyVariance_nonneg (lam : ι → ℝ) (hψ : IsState ψ) : 0 ≤ energyVariance lam ψ := by
  rw [energyVariance_centered lam hψ]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg (ψ i))

omit [DecidableEq ι] in
private theorem sum_scaled {x y : ι → ℝ} {b : ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i, ∃ d ∈ Set.Icc b 1, y i = x i * d) :
    (∑ i, x i) * b ≤ ∑ i, y i ∧ (∑ i, y i) ≤ ∑ i, x i := by
  rw [Finset.sum_mul]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨d, hd, he⟩ := h i
    exact (mul_le_mul_of_nonneg_left hd.1 (hx i)).trans_eq he.symm
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨d, hd, he⟩ := h i
    exact he.le.trans (mul_le_of_le_one_right (hx i) hd.2)

omit [DecidableEq ι] in
/-- Subtract a fixed reference energy before averaging a normalized spectral measure. -/
theorem spectral_center_sum (lam : ι → ℝ) (hψ : IsState ψ) (E : ℝ) :
    ∑ i, (lam i - E) * weight ψ i = expectedEnergy lam ψ - E := by
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, show ∑ i, weight ψ i = 1 from hψ, mul_one]
  rfl

/-- A uniform form of Eq. (138) on any interval of spectral width at most
`L ≥ 1`. The energy drop differs from `2 s V` by a nonnegative amount
at most `(5/2) s² L² V`, for every nonnegative step size. -/
theorem dbqite_energy_remainder (hψ : IsState ψ) (hs : 0 ≤ s) (hL : 1 ≤ L)
    (hlam : ∀ i, lam i ∈ Set.Icc l (l + L)) :
    let E := expectedEnergy lam ψ
    let V := energyVariance lam ψ
    expectedEnergy lam (dbqiteNext lam s ψ) - (E - 2*s*V) ∈
      Set.Icc 0 (5/2 * s^2 * L^2 * V) := by
  intro E V
  let R := spectralResponse lam ψ (Real.sqrt s)
  let x := fun i => 2*s * ((lam i - E)^2 * weight ψ i)
  let y := fun i => (lam i - E) * weight ψ i * R E - (lam i - E) * weight (dbqiteNext lam s ψ) i
  have hnonneg (i) : 0 ≤ x i :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg (ψ i)))
  have hrow (i) : ∃ d ∈ Set.Icc (1 - 5/4 * s * L^2) 1, y i = x i * d := by
    obtain ⟨d, hd, he⟩ := spectralResponse_difference lam hψ hL hlam (Real.sqrt s)
      (hlam i) (expectedEnergy_mem hψ hlam)
    rw [Real.sq_sqrt hs] at hd he
    refine ⟨d, hd, ?_⟩
    unfold x y R E
    rw [weight_dbqiteNext lam hψ s, sub_eq_iff_eq_add.mp he]
    ring
  have hx : (∑ i, x i) = 2*s*V := by
    unfold x V E
    rw [← Finset.mul_sum, energyVariance_centered lam hψ]
  have hy : (∑ i, y i) = E - expectedEnergy lam (dbqiteNext lam s ψ) := by
    unfold y
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, spectral_center_sum lam hψ,
      spectral_center_sum lam (dbqiteNext_isState lam hψ s)]
    unfold E
    ring
  have hab := sum_scaled hnonneg hrow
  rw [hx, hy] at hab
  constructor <;> linarith only [hab.1, hab.2]

/-- Theorem 16 with an explicit scale condition. The step restriction
`s L² ≤ 2/5` guarantees a drop of at least `s V` even when the initial
variance is zero. No division by the infidelity is needed. -/
theorem dbqite_cooling (hψ : IsState ψ) (hs : 0 ≤ s) (hL : 1 ≤ L)
    (hlam : ∀ i, lam i ∈ Set.Icc l (l + L)) (hstep : s * L^2 ≤ 2/5) :
    expectedEnergy lam (dbqiteNext lam s ψ) ≤
      expectedEnergy lam ψ - s * energyVariance lam ψ := by
  have h := (dbqite_energy_remainder hψ hs hL hlam).2
  have hp := mul_le_mul_of_nonneg_right hstep
    (mul_nonneg hs (energyVariance_nonneg lam hψ))
  linarith only [h, hp]

/-- For a zero-energy ground level and a spectral radius bound `L ≥ 1`,
the step cap printed below Eq. (138) implies the cooling inequality. -/
theorem dbqite_cooling_of_variance (hψ : IsState ψ) (hs : 0 ≤ s)
    (hL : 1 ≤ L) (z : ι) (hz : lam z = 0) (hlam : ∀ i, lam i ∈ Set.Icc 0 L)
    (hε : weight ψ z < 1)
    (hstep : s ≤ 2 * energyVariance lam ψ / (5 * (1 - weight ψ z) * L^4)) :
    expectedEnergy lam (dbqiteNext lam s ψ) ≤
      expectedEnergy lam ψ - s * energyVariance lam ψ := by
  have hε₀ := sub_pos.mpr hε
  have hL₀ : 0 < L := by linarith
  have hV := (lemma3_energyVarianceBounds lam z L 0 (1 - weight ψ z)
    hz (fun i => (hlam i).1) (fun i => (hlam i).2) (fun i _ => (hlam i).1) ψ hψ
    (by ring)).2
  apply dbqite_cooling hψ hs hL (l := 0) (by simpa using hlam)
  rw [le_div_iff₀ (by positivity)] at hstep
  apply le_of_mul_le_mul_left _ (show 0 < (1 - weight ψ z) * L^2 by positivity)
  linarith only [hstep, hV]

private theorem ground_response_bound (hψ : IsState ψ) (hs : 0 ≤ s) (hL : 1 ≤ L)
    (hlam : ∀ i, lam i ∈ Set.Icc 0 L) :
    spectralResponse lam ψ (Real.sqrt s) 0 - 1 ∈
      Set.Icc (2*s*expectedEnergy lam ψ * (1 - 5/4*s*L^2)) (2*s*expectedEnergy lam ψ) := by
  let R := spectralResponse lam ψ (Real.sqrt s)
  let x := fun i => 2*s * (lam i * weight ψ i)
  let y := fun i => weight ψ i * R 0 - weight (dbqiteNext lam s ψ) i
  have hnonneg (i) : 0 ≤ x i :=
    mul_nonneg (by positivity) (mul_nonneg (hlam i).1 (weight_nonneg ψ i))
  have hrow (i) : ∃ d ∈ Set.Icc (1 - 5/4 * s * L^2) 1, y i = x i * d := by
    obtain ⟨d, hd, he⟩ := spectralResponse_difference lam hψ hL (l := 0)
      (by simpa using hlam) (Real.sqrt s) (a := 0) (b := lam i)
      (by simp; linarith) (by simpa using hlam i)
    rw [Real.sq_sqrt hs] at hd he
    refine ⟨d, hd, ?_⟩
    unfold x y R
    rw [weight_dbqiteNext lam hψ s, sub_eq_iff_eq_add.mp he]
    ring
  have hx : (∑ i, x i) = 2*s*expectedEnergy lam ψ := by
    unfold x
    rw [← Finset.mul_sum, expectedEnergy]
  have hy : (∑ i, y i) = R 0 - 1 := by
    unfold y
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_weight, sum_weight,
      show normSq ψ = 1 from hψ, show normSq (dbqiteNext lam s ψ) = 1 from
        dbqiteNext_isState lam hψ s, one_mul]
  have hab := sum_scaled hnonneg hrow
  rw [hx, hy] at hab
  exact hab

/-- The leading gain in ground-state fidelity is `2 s E F`, with a factor
of the input fidelity `F` missing in Eq. (25). This explicit quadratic
remainder also covers zero overlap and exact eigenstates. -/
theorem dbqite_fidelity_remainder (hψ : IsState ψ) (hs : 0 ≤ s) (hL : 1 ≤ L)
    (z : ι) (hz : lam z = 0) (hlam : ∀ i, lam i ∈ Set.Icc 0 L) :
    let F := weight ψ z
    let E := expectedEnergy lam ψ
    F + 2*s*E*F - weight (dbqiteNext lam s ψ) z ∈
      Set.Icc 0 (5/2 * s^2 * L^2 * E * F) := by
  intro F E
  have hb := ground_response_bound hψ hs hL hlam
  rw [weight_dbqiteNext lam hψ s, hz]
  unfold F E
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hb.2 (weight_nonneg ψ z)]
  · linarith only [mul_le_mul_of_nonneg_right hb.1 (weight_nonneg ψ z)]

/-- The fidelity step of Theorem 17 follows directly from the spectral
response whenever `s L² ≤ 2/5` and `Δ` is a lower bound on all excitation
energies. No bound on derivatives of characteristic functions is required. -/
theorem dbqite_fidelity_gain (hψ : IsState ψ) (hs : 0 ≤ s) (hL : 1 ≤ L)
    (z : ι) (hz : lam z = 0) (hlam : ∀ i, lam i ∈ Set.Icc 0 L)
    {Δ : ℝ} (hgap : ∀ i, i ≠ z → Δ ≤ lam i) (hstep : s * L^2 ≤ 2/5) :
    weight ψ z * (1 + s * Δ * (1 - weight ψ z)) ≤ weight (dbqiteNext lam s ψ) z := by
  have h := (dbqite_fidelity_remainder hψ hs hL z hz hlam).2
  have hE := (lemma3_energyVarianceBounds lam z L Δ (1 - weight ψ z)
    hz (fun i => (hlam i).1) (fun i => (hlam i).2) hgap ψ hψ (by ring)).1
  have hp := mul_le_mul_of_nonneg_right hstep
    (mul_nonneg (mul_nonneg hs (expectedEnergy_mem hψ hlam).1) (weight_nonneg ψ z))
  linarith only [h, hp, mul_le_mul_of_nonneg_right hE (mul_nonneg hs (weight_nonneg ψ z))]

end Qatlib.Papers.ImagDBrak24.MainResults
