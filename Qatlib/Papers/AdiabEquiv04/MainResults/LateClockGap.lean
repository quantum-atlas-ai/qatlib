/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPoincare
public import Qatlib.Papers.AdiabEquiv04.MainResults.EarlyClockGap

@[expose] public section

/-!
# Uniform inverse-square gap of the reduced clock Hamiltonian

For [AharonovEtAl2007Adiabatic], Lemma 3.5, the anchored path bound applies
to a vector in the two lowest eigenspaces whose time-zero coordinate vanishes.
The initial term acts as identity on this vector. The final term is the path
energy, so the second eigenvalue is at least `1 - s + s/(2L²)`.
A normalized constant trial vector gives the lowest eigenvalue at most `1 - s`.
Together with the small-parameter estimate this proves a uniform gap on `[0,1]`.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.SpectralGap (rayleigh_S0Init)
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The Rayleigh form of Eq. (8) is half the sum of squared clock differences. -/
private theorem final_clock_energy {L : ℕ} (hL : 1 ≤ L) (v : Vector (Fin (L + 1))) :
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

/-- The Rayleigh form along the affine reduced clock path separates into the endpoint forms. -/
private theorem clock_rayleigh_affine {L : ℕ} (s : ℝ) (v : Vector (Fin (L + 1))) :
    rayleigh (HS0 L s).mat v =
      (1 - s) * rayleigh (S0Init L) v + s * rayleigh (S0Final L) v := by
  change rayleigh (((↑(1 - s) : ℂ) • S0Init L) + (s : ℂ) • S0Final L) v = _
  rw [rayleigh_add, rayleigh_real_smul, rayleigh_real_smul]

/-- A quadratic lower bound on the codimension-one subspace with first coordinate zero is a
lower bound on the second-lowest Hermitian eigenvalue. -/
private theorem second_energy_ge_anchored {L : ℕ} (H : Hamiltonian (Fin (L + 1)))
    (hcard : 2 ≤ Fintype.card (Fin (L + 1))) (c : ℝ)
    (hbound : ∀ v : Vector (Fin (L + 1)), v 0 = 0 → c * normSq v ≤ rayleigh H.mat v) :
    c ≤ secondLowestEnergy H hcard := by
  let j : Fin (Fintype.card (Fin (L + 1))) := ⟨Fintype.card (Fin (L + 1)) - 2, by omega⟩
  let b := orderedHermitianBasis H.herm
  let S := spectralSpan b (Finset.Ici j)
  have hd : Module.finrank ℂ S = 2 := by
    rw [spectralSpan_finrank, Fin.card_Ici]
    change Fintype.card (Fin (L + 1)) - (Fintype.card (Fin (L + 1)) - 2) = 2
    omega
  let e : S →ₗ[ℂ] ℂ := (EuclideanSpace.projₗ 0).comp S.subtype
  have hk : LinearMap.ker e ≠ ⊥ := by
    intro h
    have hdim := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    rw [hd, Module.finrank_self] at hdim
    omega
  obtain ⟨v, hv, hvn⟩ := (LinearMap.ker e).ne_bot_iff.mp hk
  let w : EuclideanSpace ℂ (Fin (L + 1)) := v
  have hw : w ∈ S := v.property
  have hwn : w ≠ 0 := fun h => hvn (Subtype.ext h)
  have hzero : w.ofLp 0 = 0 := LinearMap.mem_ker.mp hv
  have hnorm : normSq w.ofLp = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [normSq, Complex.sq_norm]
  have hform : rayleigh H.mat w.ofLp = (inner ℂ w (H.mat.toEuclideanLin w)).re := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hupper : (inner ℂ w (H.mat.toEuclideanLin w)).re ≤ secondLowestEnergy H hcard * ‖w‖ ^ 2 := by
    rw [orderedHermitian_rayleigh H.herm, spectral_norm_sq_basis b, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : j ≤ k
    · exact mul_le_mul_of_nonneg_right (H.herm.eigenvalues₀_antitone hk) (Complex.normSq_nonneg _)
    · have hz := spectralSpan_repr_zero b (Finset.Ici j) hw (by simpa using hk)
      change (orderedHermitianBasis H.herm).repr w k = 0 at hz
      rw [hz]
      simp
  have hlower := hbound w.ofLp hzero
  rw [hform, hnorm] at hlower
  exact le_of_mul_le_mul_right (hlower.trans hupper) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hwn))

/-- The initial clock matrix contributes the full squared norm on the subspace anchored at zero. -/
private theorem initial_anchored_norm {L : ℕ} (v : Vector (Fin (L + 1))) (hzero : v 0 = 0) :
    rayleigh (S0Init L) v = normSq v := by
  rw [rayleigh_S0Init]
  unfold normSq
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val = 0
  · have he : i = 0 := Fin.ext h
    simp [he, hzero]
  · simp [h]

/-- The normalized constant clock vector has zero path energy and initial-term Rayleigh form
at most one, giving the ground-energy bound used in the variational proof. -/
private theorem ground_energy_clock_le {L : ℕ} (hL : 1 ≤ L) (s : ℝ) (hs : s ≤ 1)
    (hcard : 0 < Fintype.card (Fin (L + 1))) : groundEnergy (HS0 L s) hcard ≤ 1 - s := by
  let u : Vector (Fin (L + 1)) := fun _ => (((Real.sqrt ((L : ℝ) + 1))⁻¹ : ℝ) : ℂ)
  have hN : 0 < (L : ℝ) + 1 := by positivity
  have hu : IsNormalized u := by
    simp only [IsNormalized, normSq, u, Complex.normSq_ofReal, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [← pow_two, inv_pow, Real.sq_sqrt hN.le, mul_inv_cancel₀ hN.ne']
  have hin : rayleigh (S0Init L) u ≤ 1 := by
    rw [← hu, rayleigh_S0Init]
    unfold normSq
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  have hf : rayleigh (S0Final L) u = 0 := by
    rw [final_clock_energy hL]
    simp [u]
  have he := groundEnergy_le_rayleigh (HS0 L s) hcard u hu
  rw [clock_rayleigh_affine, hf, mul_zero, add_zero] at he
  exact he.trans (by simpa using mul_le_mul_of_nonneg_left hin (sub_nonneg.mpr hs))

/-- The reduced clock gap is at least `s/(2L²)` on the interpolation interval.
This gives the paper's inverse-square gap on the entire later branch. -/
theorem clock_gap_from_path_energy (L : ℕ) (hL : 1 ≤ L) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    GapAtLeast (HS0 L s) (s / (2 * (L : ℝ) ^ 2)) := by
  have hcard : 2 ≤ Fintype.card (Fin (L + 1)) := by simpa using (show 2 ≤ L + 1 by omega)
  have hLr : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hden : 0 < 2 * (L : ℝ) ^ 2 := by positivity
  have hsecond : 1 - s + s / (2 * (L : ℝ) ^ 2) ≤ secondLowestEnergy (HS0 L s) hcard := by
    apply second_energy_ge_anchored (HS0 L s) hcard
    intro v hv
    have hP := anchored_clock_poincare v hv
    have henergy : (s / (2 * (L : ℝ) ^ 2)) * normSq v ≤ s * rayleigh (S0Final L) v := by
      rw [final_clock_energy hL, div_mul_eq_mul_div, div_le_iff₀ hden]
      have hb := mul_le_mul_of_nonneg_left hP hs
      nlinarith only [hb]
    rw [clock_rayleigh_affine, initial_anchored_norm v hv, add_mul]
    exact add_le_add_right henergy _
  have hground := ground_energy_clock_le hL s hs' (by omega : 0 < Fintype.card (Fin (L + 1)))
  refine ⟨hcard, ?_⟩
  change s / (2 * (L : ℝ) ^ 2) ≤
    secondLowestEnergy (HS0 L s) hcard - groundEnergy (HS0 L s) _
  linarith

/-- Lemma 3.5, later interval. The lower bound is uniform over `1/3 ≤ s ≤ 1`. -/
theorem late_clock_gap (L : ℕ) (hL : 1 ≤ L) (s : ℝ) (hs : 1 / 3 ≤ s) (hs' : s ≤ 1) :
    GapAtLeast (HS0 L s) (1 / (6 * (L : ℝ) ^ 2)) := by
  obtain ⟨hcard, hgap⟩ := clock_gap_from_path_energy L hL s (by linarith) hs'
  have hLr : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hle : 1 / (6 * (L : ℝ) ^ 2) ≤ s / (2 * (L : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (L : ℝ))]
  exact ⟨hcard, hle.trans hgap⟩

/-- Lemma 3.5 with a constant uniform in clock length and interpolation parameter. -/
theorem uniform_clock_gap (L : ℕ) (hL : 1 ≤ L) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    GapAtLeast (HS0 L s) (1 / (6 * (L : ℝ) ^ 2)) := by
  by_cases h : 1 / 3 ≤ s
  · exact late_clock_gap L hL s h hs'
  · obtain ⟨hcard, hgap⟩ := small_s_clock_gap L hL s hs (by linarith)
    have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hle : 1 / (6 * (L : ℝ) ^ 2) ≤ (1 / 3 : ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith
    exact ⟨hcard, hle.trans hgap⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
