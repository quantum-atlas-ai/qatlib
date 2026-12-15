/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Sketches.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.EigenRayleigh
public import Qatlib.Papers.AdiabEquiv04.MainResults.SpectralGap

@[expose] public section

/-!
# Spectral gap of the reduced clock path at small interpolation parameters

The small-parameter branch of [AharonovEtAl2007Adiabatic], Lemma 3.5,
concerns the actual clock matrices of Eqs. (7) and (8). The final matrix is
half the Gram matrix of the path differences. A vector in the span of the
two lowest eigenvectors can be chosen with zero initial clock coordinate.
The initial matrix acts as the identity on that vector, giving a lower
bound on the second eigenvalue by the Rayleigh principle.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators ComplexOrder
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.SpectralGap (rayleigh_S0Init)
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The path incidence matrix takes the difference across each consecutive clock pair. -/
def clockDiff (L : ℕ) : Matrix (Fin L) (Fin (L + 1)) ℂ :=
  fun e i => (if e.castSucc = i then 1 else 0) - (if e.succ = i then 1 else 0)

/-- Two coordinate selectors have at most one simultaneous match. -/
private theorem sum_edge_selectors {L : ℕ} (f g : Fin L → Fin (L + 1))
    (hf : Function.Injective f) (i j : Fin (L + 1)) :
    (∑ e, (if f e = i then (1 : ℂ) else 0) * (if g e = j then 1 else 0)) =
      if ∃ e, f e = i ∧ g e = j then 1 else 0 := by
  classical
  by_cases h : ∃ e, f e = i ∧ g e = j
  · obtain ⟨e, hei, hej⟩ := h
    rw [ite_eq_left ⟨e, hei, hej⟩, Finset.sum_eq_single e]
    · simp [hei, hej]
    · intro a _ ha
      have hne : f a ≠ i := fun h => ha (hf (h.trans hei.symm))
      simp [hne]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : f e = i
    · have hn : g e ≠ j := fun hj => h ⟨e, he, hj⟩
      simp [hn]
    · simp [he]

/-- Eq. (8) is half the Gram matrix of the consecutive clock differences. -/
theorem final_eq_gram (L : ℕ) (hL : 1 ≤ L) :
    S0Final L = (1 / 2 : ℂ) • ((clockDiff L)ᴴ * clockDiff L) := by
  ext i j
  have hll : (∃ e : Fin L, e.castSucc = i ∧ e.castSucc = j) ↔ i = j ∧ i.val < L := by
    constructor
    · rintro ⟨e, rfl, rfl⟩
      exact ⟨rfl, e.isLt⟩
    · rintro ⟨rfl, hi⟩
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl, Fin.ext rfl⟩
  have hrr : (∃ e : Fin L, e.succ = i ∧ e.succ = j) ↔ i = j ∧ 0 < i.val := by
    constructor
    · rintro ⟨e, rfl, rfl⟩
      exact ⟨rfl, Nat.zero_lt_succ _⟩
    · rintro ⟨rfl, hi⟩
      refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_, Fin.ext ?_⟩ <;>
        simp only [Fin.val_succ] <;> omega
  have hlr : ∀ a b : Fin (L + 1),
      (∃ e : Fin L, e.castSucc = a ∧ e.succ = b) ↔ a.val + 1 = b.val := by
    intro a b
    constructor
    · rintro ⟨e, rfl, rfl⟩
      rfl
    · intro hab
      exact ⟨⟨a.val, by omega⟩, Fin.ext rfl, Fin.ext hab⟩
  have hrl : (∃ e : Fin L, e.succ = i ∧ e.castSucc = j) ↔ j.val + 1 = i.val := by
    simpa only [and_comm] using hlr j i
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    clockDiff, star_sub, apply_ite star, star_zero, star_one]
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, sum_edge_selectors Fin.castSucc Fin.castSucc
    (Fin.castSucc_injective L), sum_edge_selectors Fin.castSucc Fin.succ (Fin.castSucc_injective L),
    sum_edge_selectors Fin.succ Fin.castSucc (Fin.succ_injective L),
    sum_edge_selectors Fin.succ Fin.succ (Fin.succ_injective L), hll, hrr, hlr, hrl]
  unfold S0Final
  by_cases hij : i = j
  · subst j
    have hLn : L ≠ 0 := by omega
    by_cases hi : i.val = 0
    · simp [hi, hLn]
    · by_cases hlast : i.val = L
      · simp [hlast, hLn]
      · have hlt : i.val < L := by omega
        have hp : 0 < i.val := by omega
        norm_num [hi, hlast, hlt, hp]
  · by_cases h : i.val + 1 = j.val
    · have hn : j.val + 1 ≠ i.val := by omega
      simp [hij, h, hn]
    · by_cases h' : j.val + 1 = i.val <;> simp [hij, h, h']

/-- The reduced final clock matrix has nonnegative Rayleigh expression. -/
private theorem final_rayleigh_nonneg (L : ℕ) (hL : 1 ≤ L) (ψ : Vector (Fin (L + 1))) :
    0 ≤ rayleigh (S0Final L) ψ := by
  rw [final_eq_gram L hL, ← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div,
    rayleigh_real_smul]
  apply mul_nonneg (by norm_num)
  have h := (posSemidef_conjTranspose_mul_self (clockDiff L)).dotProduct_mulVec_nonneg ψ
  exact (Complex.nonneg_iff.mp h).1

/-- A vector with zero at time zero has its full squared norm in the quadratic form of Eq. (7). -/
private theorem init_rayleigh_of_zero {L : ℕ} (ψ : Vector (Fin (L + 1))) (hz : ψ 0 = 0) :
    rayleigh (S0Init L) ψ = normSq ψ := by
  rw [rayleigh_S0Init]
  unfold normSq
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val = 0
  · have h0 : i = 0 := Fin.ext h
    simp [h0, hz]
  · simp [h]

/-- The quadratic form at a coordinate vector is the real part of its diagonal entry. -/
private theorem rayleigh_coordinate {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i : ι) : rayleigh A (basisKet i) = (A i i).re := by
  have he : basisKet i = Pi.single i (1 : ℂ) := by
    ext j
    by_cases h : j = i <;> simp [basisKet, h]
  rw [rayleigh, he, Matrix.mulVec_single_one]
  unfold dotProduct
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- For any basis of at least two clock values, the two lowest eigenvectors span a
nonzero vector whose first clock coordinate vanishes. Its Rayleigh form is at most the
second-lowest eigenvalue times its squared norm. -/
private theorem low_vector_zero {L : ℕ} (H : Hamiltonian (Fin (L + 1)))
    (hL : 2 ≤ Fintype.card (Fin (L + 1))) :
    ∃ ψ : Vector (Fin (L + 1)), ψ 0 = 0 ∧ 0 < normSq ψ ∧
      rayleigh H.mat ψ ≤ secondLowestEnergy H hL * normSq ψ := by
  let i : Fin (Fintype.card (Fin (L + 1))) := ⟨Fintype.card (Fin (L + 1)) - 2, by omega⟩
  let b := orderedHermitianBasis H.herm
  let S := spectralSpan b (Finset.Ici i)
  have hd : Module.finrank ℂ S = 2 := by
    rw [spectralSpan_finrank, Fin.card_Ici]
    change Fintype.card (Fin (L + 1)) - (Fintype.card (Fin (L + 1)) - 2) = 2
    omega
  let eval : S →ₗ[ℂ] ℂ := (EuclideanSpace.projₗ 0).comp S.subtype
  have hk : LinearMap.ker eval ≠ ⊥ := by
    intro he
    have hinj := (LinearMap.ker_eq_bot.mp he)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hd, Module.finrank_self] at hle
    omega
  obtain ⟨v, hv, hvn⟩ := (LinearMap.ker eval).ne_bot_iff.mp hk
  let w : EuclideanSpace ℂ (Fin (L + 1)) := v
  have hwn : w ≠ 0 := fun hz => hvn (Subtype.ext hz)
  have hw : w ∈ S := v.property
  have hz : w.ofLp 0 = 0 := LinearMap.mem_ker.mp hv
  have hsq : normSq w.ofLp = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [normSq, Complex.sq_norm]
  have hupper : (inner ℂ w (H.mat.toEuclideanLin w)).re ≤ secondLowestEnergy H hL * ‖w‖ ^ 2 := by
    rw [orderedHermitian_rayleigh H.herm, spectral_norm_sq_basis b, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    by_cases hj : i ≤ j
    · exact mul_le_mul_of_nonneg_right (H.herm.eigenvalues₀_antitone hj) (Complex.normSq_nonneg _)
    · have hzero := spectralSpan_repr_zero b (Finset.Ici i) hw (by simpa using hj)
      change (orderedHermitianBasis H.herm).repr w j = 0 at hzero
      rw [hzero]
      simp
  have hform : rayleigh H.mat w.ofLp = (inner ℂ w (H.mat.toEuclideanLin w)).re := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  exact ⟨w.ofLp, hz, by rw [hsq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hwn),
    by rw [hform, hsq]; exact hupper⟩

/-- The reduced clock path has gap at least `1 - 3s/2` in the small-parameter branch
of [AharonovEtAl2007Adiabatic], Lemma 3.5. In particular, this implies the stated
constant gap bound for `s < 1/3`. -/
theorem early_clock_gap (L : ℕ) (hL : 1 ≤ L) (s : ℝ) (hs : 0 ≤ s) :
    GapAtLeast (HS0 L s) (1 - 3 * s / 2) := by
  have hcard : 2 ≤ Fintype.card (Fin (L + 1)) := by simpa using (show 2 ≤ L + 1 by omega)
  let H := HS0 L s
  have hform (ψ : Vector (Fin (L + 1))) :
      rayleigh H.mat ψ = (1 - s) * rayleigh (S0Init L) ψ + s * rayleigh (S0Final L) ψ := by
    change rayleigh (((↑(1 - s) : ℂ) • S0Init L) + (s : ℂ) • S0Final L) ψ = _
    rw [rayleigh_add, rayleigh_real_smul, rayleigh_real_smul]
  obtain ⟨ψ, hz, hnorm, hupper⟩ := low_vector_zero H hcard
  have hlower : (1 - s) * normSq ψ ≤ rayleigh H.mat ψ := by
    rw [hform, init_rayleigh_of_zero ψ hz]
    exact le_add_of_nonneg_right (mul_nonneg hs (final_rayleigh_nonneg L hL ψ))
  have hsecond : 1 - s ≤ secondLowestEnergy H hcard :=
    le_of_mul_le_mul_right (hlower.trans hupper) hnorm
  have hre : rayleigh H.mat (basisKet 0) = s / 2 := by
    rw [hform, rayleigh_coordinate, rayleigh_coordinate]
    norm_num [S0Init, S0Final]
    ring
  have hground := groundEnergy_le_rayleigh H (by omega : 0 < Fintype.card (Fin (L + 1)))
    (basisKet 0) (isNormalized_basisKet 0)
  rw [hre] at hground
  refine ⟨hcard, ?_⟩
  change 1 - 3 * s / 2 ≤ secondLowestEnergy H hcard - groundEnergy H _
  linarith

/-- The constant lower bound in the small-parameter branch of Lemma 3.5. -/
theorem small_s_clock_gap (L : ℕ) (hL : 1 ≤ L) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1 / 3) :
    GapAtLeast (HS0 L s) (1 / 3) := by
  obtain ⟨hcard, hgap⟩ := early_clock_gap L hL s hs
  exact ⟨hcard, (by linarith : (1 / 3 : ℝ) ≤ 1 - 3 * s / 2).trans hgap⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
