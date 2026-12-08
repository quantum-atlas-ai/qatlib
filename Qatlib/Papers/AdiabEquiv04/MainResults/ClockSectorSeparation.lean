/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockInputPenaltyErratum
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPoincare
public import Qatlib.Papers.AdiabEquiv04.MainResults.EarlyClockGap

@[expose] public section

/-!
# Ground-energy separation between computational input sectors

[AharonovEtAl2007Adiabatic], Lemma 3.12, printed pp. 15–17,
requires that a nonzero input sector have a higher ground energy than
the all-zero sector. The time-zero penalty and the path energy give
the separation directly by the anchored Poincaré inequality.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.SpectralGap (rayleigh_S0Init)

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The initial clock energy is the squared norm outside the time-zero coordinate. -/
private theorem clock_init_energy {L : ℕ} (v : Vector (Fin (L + 1))) :
    rayleigh (S0Init L) v = normSq v - Complex.normSq (v 0) := by
  rw [rayleigh_S0Init]
  calc
    _ = ∑ t : Fin (L + 1), (Complex.normSq (v t) -
        if t = 0 then Complex.normSq (v 0) else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t = 0
      · subst t
        simp
      · have ht' : t.val ≠ 0 := fun h => ht (Fin.ext h)
        simp [ht, ht']
    _ = _ := by simp [Finset.sum_sub_distrib, normSq]

/-- The final clock energy is half the sum of squared consecutive differences. -/
private theorem clock_final_energy {L : ℕ} (hL : 1 ≤ L) (v : Vector (Fin (L + 1))) :
    rayleigh (S0Final L) v = (1 / 2) * ∑ l : Fin L, Complex.normSq (v l.succ - v l.castSucc) := by
  rw [final_eq_gram L hL, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    rayleigh_real_smul]
  congr 1
  unfold rayleigh
  rw [← mulVec_mulVec, dotProduct_star_mulVec_left, ← normSq_eq_re_dotProduct]
  apply Finset.sum_congr rfl
  intro l _
  have hrow : (clockDiff L *ᵥ v) l = v l.castSucc - v l.succ := by
    simp [Matrix.mulVec, dotProduct, clockDiff, sub_mul, Finset.sum_sub_distrib, ite_mul]
  rw [hrow, show v l.castSucc - v l.succ = -(v l.succ - v l.castSucc) by ring,
    Complex.normSq_neg]

/-- The Rayleigh functional of the clock interpolation is affine in the interpolation parameter. -/
private theorem clock_affine_energy {L : ℕ} (s : ℝ) (v : Vector (Fin (L + 1))) :
    rayleigh (HS0 L s).mat v =
      (1 - s) * rayleigh (S0Init L) v + s * rayleigh (S0Final L) v := by
  change rayleigh (((↑(1 - s) : ℂ) • S0Init L) + (s : ℂ) • S0Final L) v = _
  rw [rayleigh_add, rayleigh_real_smul, rayleigh_real_smul]

/-- The paper's comparison projector contributes precisely the squared time-zero amplitude. -/
private theorem clock_first_energy {L : ℕ} (v : Vector (Fin (L + 1))) :
    rayleigh (sectorInput L 1).mat v = Complex.normSq (v 0) := by
  have h : (sectorInput L 1).mat = basisProj (fun t : Fin (L + 1) => t = 0) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [sectorInput, basisProj]
    · simp [sectorInput, basisProj, hij]
  rw [h, rayleigh_basisProj]
  simp

/-- The time-zero projector and the final path energy control the norm on every clock vector. -/
theorem clock_anchored_energy {L : ℕ} (hL : 1 ≤ L) (v : Vector (Fin (L + 1))) :
    normSq v / (4 * (L : ℝ) ^ 2) ≤ rayleigh (S0Final L) v + Complex.normSq (v 0) := by
  let w : Vector (Fin (L + 1)) := fun i => v i - v 0
  have hw := anchored_clock_poincare w (by simp [w])
  have hdiff (i : Fin L) : w i.succ - w i.castSucc = v i.succ - v i.castSucc := by
    dsimp [w]
    ring
  simp only [hdiff] at hw
  have hnorm : normSq v ≤ 2 * normSq w + 2 * ((L : ℝ) + 1) * Complex.normSq (v 0) := by
    have hpoint (i : Fin (L + 1)) :
        Complex.normSq (v i) ≤ 2 * Complex.normSq (w i) + 2 * Complex.normSq (v 0) := by
      simp only [w, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg ((v i).re - 2 * (v 0).re), sq_nonneg ((v i).im - 2 * (v 0).im)]
    calc
      _ ≤ ∑ i : Fin (L + 1),
          (2 * Complex.normSq (w i) + 2 * Complex.normSq (v 0)) :=
        Finset.sum_le_sum (fun i _ => hpoint i)
      _ = _ := by
        simp only [normSq, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : 0 < (L : ℝ) := zero_lt_one.trans_le hLr
  have hsize : 2 * ((L : ℝ) + 1) ≤ 4 * (L : ℝ) ^ 2 := by
    nlinarith only [hLr, mul_le_mul_of_nonneg_right hLr hLpos.le]
  have hzero := mul_le_mul_of_nonneg_right hsize (Complex.normSq_nonneg (v 0))
  rw [clock_final_energy hL]
  apply (div_le_iff₀ (by positivity : 0 < 4 * (L : ℝ) ^ 2)).2
  linarith only [hnorm, hw, hzero, show
    ((1 / 2) * (∑ l : Fin L, Complex.normSq (v l.succ - v l.castSucc)) + Complex.normSq (v 0)) *
      (4 * (L : ℝ) ^ 2) =
    2 * ((L : ℝ) ^ 2 * ∑ l : Fin L, Complex.normSq (v l.succ - v l.castSucc)) +
      (4 * (L : ℝ) ^ 2) * Complex.normSq (v 0) by ring]

/-- The normalized constant clock vector gives the uniform trial upper bound for the zero sector. -/
theorem clock_ground_const_upper {L : ℕ} (hL : 1 ≤ L) (s : ℝ)
    (hc : 0 < Fintype.card (Fin (L + 1))) :
    groundEnergy (HS0 L s) hc ≤ (1 - s) * (1 - 1 / ((L : ℝ) + 1)) := by
  let u : Vector (Fin (L + 1)) := fun _ => (↑((Real.sqrt ((L : ℝ) + 1))⁻¹) : ℂ)
  have hLpos : 0 < (L : ℝ) + 1 := by positivity
  have hpoint (i : Fin (L + 1)) : Complex.normSq (u i) = 1 / ((L : ℝ) + 1) := by
    simp only [u, Complex.normSq_ofReal, ← pow_two, inv_pow, Real.sq_sqrt hLpos.le, one_div]
  have hu : IsNormalized u := by
    unfold IsNormalized normSq
    simp only [hpoint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
  have h := groundEnergy_le_rayleigh (HS0 L s) hc u hu
  rw [clock_affine_energy, clock_init_energy, show normSq u = 1 from hu, hpoint 0,
    clock_final_energy hL] at h
  simpa [u] using h

/-- Nonzero input sectors are separated in ground energy from the zero-input reduced clock path. -/
theorem clock_sector_separation {L wt : ℕ} (hL : 1 ≤ L) (hwt : 1 ≤ wt)
    (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hc : 0 < Fintype.card (Fin (L + 1))) :
    groundEnergy (HS0 L s) hc + 1 / (4 * (L : ℝ) ^ 2) ≤
      groundEnergy ((HS0 L s).add (sectorInput L wt)) hc := by
  have hFirst : 1 - s + s / (4 * (L : ℝ) ^ 2) ≤
      groundEnergy ((HS0 L s).add (sectorInput L 1)) hc := by
    obtain ⟨v, hv⟩ := exists_groundVec ((HS0 L s).add (sectorInput L 1)) hc
    rw [← rayleigh_of_groundVector _ _ _ hv]
    change _ ≤ rayleigh ((HS0 L s).mat + (sectorInput L 1).mat) v
    rw [rayleigh_add, clock_affine_energy, clock_init_energy, clock_first_energy,
      show normSq v = 1 from hv.1]
    have ha := clock_anchored_energy hL v
    rw [show normSq v = 1 from hv.1] at ha
    have hb := mul_le_mul_of_nonneg_left ha hs₀
    rw [← div_eq_mul_one_div] at hb
    nlinarith only [hb]
  have hm := ((input_psd_fix hL hwt).2.2.2.2 (HS0 L s)).2 hc
  have hg := clock_ground_const_upper hL s hc
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : 0 < (L : ℝ) := zero_lt_one.trans_le hLr
  have hscale : 1 / (4 * (L : ℝ) ^ 2) ≤ 1 / ((L : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [hLr, mul_le_mul_of_nonneg_right hLr hLpos.le]
  have hrest := mul_le_mul_of_nonneg_left hscale (sub_nonneg.mpr hs₁)
  have hcombine : groundEnergy (HS0 L s) hc + 1 / (4 * (L : ℝ) ^ 2) ≤
      1 - s + s / (4 * (L : ℝ) ^ 2) := by
    let d := 1 / (4 * (L : ℝ) ^ 2)
    let c := 1 / ((L : ℝ) + 1)
    change groundEnergy (HS0 L s) hc + d ≤ 1 - s + s / (4 * (L : ℝ) ^ 2)
    rw [div_eq_mul_one_div s]
    change _ ≤ 1 - s + s * d
    calc
      _ ≤ (1 - s) * (1 - c) + d := add_le_add hg le_rfl
      _ = (1 - s) - (1 - s) * c + d := by ring
      _ ≤ (1 - s) - (1 - s) * d + d := by
        change (1 - s) * d ≤ (1 - s) * c at hrest
        linarith only [hrest]
      _ = _ := by ring
  exact hcombine.trans (hFirst.trans hm)

end Qatlib.Papers.AdiabEquiv04.MainResults
