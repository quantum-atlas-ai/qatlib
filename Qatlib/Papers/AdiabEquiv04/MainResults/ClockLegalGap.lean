/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockLegalBlocks
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockSectorSeparation
public import Qatlib.Papers.AdiabEquiv04.MainResults.FiniteSecondPerturbation
public import Qatlib.Papers.AdiabEquiv04.MainResults.LateClockGap

@[expose] public section

/-!
# The spectral gap of the full legal-clock Hamiltonian

The spectral-gap conclusion of [AharonovEtAl2007Adiabatic], Lemma 3.12,
printed pp. 16–17, follows by comparing the nonzero-input sector energies
with the ground and second energies of the zero-input sector.
Eigenvalues are counted with multiplicity.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.Perturbation

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Scaling a lower Rayleigh bound on unit vectors gives a bound on every vector. -/
private theorem rayleigh_scale_lower {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (b : ℝ) (v : Vector ι)
    (h : IsNormalized (unitVec v) → b ≤ rayleigh M (unitVec v)) :
    b * normSq v ≤ rayleigh M v := by
  by_cases hv : v = 0
  · subst v
    simp [rayleigh, normSq]
  · rw [rayleigh_unitVec M hv, mul_comm b]
    exact mul_le_mul_of_nonneg_left (h (normSq_unitVec hv)) (normSq_nonneg_aux v)

/-- The zero input word has no input penalty in the sector matrix. -/
private theorem sector_path_zero (n L : ℕ) (s : ℝ) :
    sectorPath L s (inputWt (fun _ : Fin n => (0 : Fin 2))) = HS0 L s := by
  have hw : inputWt (fun _ : Fin n => (0 : Fin 2)) = 0 := by simp [inputWt]
  have hz : (sectorInput L 0).mat = 0 := by
    simp [sectorInput]
  have he (A B : Hamiltonian (Fin (L + 1))) (h : A.mat = B.mat) : A = B := by
    cases A
    cases B
    simp_all
  apply he
  change (HS0 L s).mat + (sectorInput L (inputWt (fun _ : Fin n => (0 : Fin 2)))).mat = _
  rw [hw, hz, add_zero]

/-- A lower Rayleigh bound valid in every sector is valid in the whole legal space. -/
private theorem block_rayleigh_lower {n L : ℕ} (s b : ℝ) (v : Vector (LegalClockBasis n L))
    (hv : IsNormalized v)
    (h : ∀ x : CompBasis n,
      b * normSq (fun t : Fin (L + 1) => v (x, t)) ≤
        rayleigh (sectorPath L s (inputWt x)).mat (fun t => v (x, t))) :
    b ≤ rayleigh (sectorBlocks n L s) v := by
  have hSum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => h x)
  rw [← Finset.mul_sum, ← sector_blocks_normSq, show normSq v = 1 from hv, mul_one] at hSum
  rwa [sector_blocks_rayleigh]

/-- Lemma 3.12 on the actual physical restriction. The lowest energy is that of the
zero-input reduced clock path and the full legal gap is at least `1/(6L²)`. -/
theorem source_legal_energy_gap {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (s : ℝ)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    let hc : 0 < Fintype.card (Fin (L + 1)) := by simp
    let hh : 0 < Fintype.card (LegalClockBasis n L) := Fintype.card_pos_iff.mpr inferInstance
    groundEnergy (legalPath hL gates s) hh = groundEnergy (HS0 L s) hc ∧
      GapAtLeast (legalPath hL gates s) (1 / (6 * (L : ℝ) ^ 2)) := by
  intro hc hh
  let H := legalPath hL gates s
  let A := HS0 L s
  let a := groundEnergy A hc
  let d := 1 / (6 * (L : ℝ) ^ 2)
  let x₀ : CompBasis n := fun _ => 0
  let U := sectorChange (L := L) gates
  have hU : Uᴴ * U = 1 := sector_change_isometry gates
  have hU' : U * Uᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (LegalClockBasis n L))).mp hU
  have hmat : (restrict U H hU).mat = sectorBlocks n L s := source_legal_blocks hL gates s
  have htwo : 2 ≤ Fintype.card (LegalClockBasis n L) := by
    change 2 ≤ Fintype.card (CompBasis n × Fin (L + 1))
    have hn : 0 < Fintype.card (CompBasis n) := Fintype.card_pos_iff.mpr inferInstance
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (show 2 ≤ L + 1 by omega).trans (Nat.le_mul_of_pos_left _ hn)
  have hOne : 1 ≤ L := by omega
  have hLr : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hscale : d ≤ 1 / (4 * (L : ℝ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg (L : ℝ)]
  have hz : sectorPath L s (inputWt x₀) = A := sector_path_zero n L s
  obtain ⟨hclock, hgap⟩ := uniform_clock_gap L hOne s hs₀ hs₁
  have hsecond : a + d ≤ secondLowestEnergy A hclock := by
    change d ≤ secondLowestEnergy A hclock - a at hgap
    linarith
  obtain ⟨ζ, hζ⟩ := exists_groundVec A hc
  let z : Vector (LegalClockBasis n L) := fun p => if p.1 = x₀ then ζ p.2 else 0
  have hzSlice : (fun t : Fin (L + 1) => z (x₀, t)) = ζ := by funext t; simp [z]
  have hzOther (x : CompBasis n) (hx : x ≠ x₀) : (fun t : Fin (L + 1) => z (x, t)) = 0 := by
    funext t
    simp [z, hx]
  have hzn : IsNormalized z := by
    change normSq z = 1
    rw [sector_blocks_normSq, Finset.sum_eq_single x₀]
    · rw [hzSlice]
      exact hζ.1
    · intro x _ hx
      rw [hzOther x hx]
      simp [normSq]
    · simp
  have hzr : rayleigh (sectorBlocks n L s) z = a := by
    rw [sector_blocks_rayleigh, Finset.sum_eq_single x₀]
    · rw [hzSlice, hz]
      exact rayleigh_of_groundVector A hc ζ hζ
    · intro x _ hx
      simp [hzOther x hx, rayleigh]
    · simp
  have hOrth (v : Vector (LegalClockBasis n L)) :
      (star z) ⬝ᵥ v = (star ζ) ⬝ᵥ (fun t : Fin (L + 1) => v (x₀, t)) := by
    unfold dotProduct
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x₀]
    · simp [z]
    · intro x _ hx
      simp [z, hx]
    · simp
  have hOther (x : CompBasis n) (hx : x ≠ x₀) (v : Vector (Fin (L + 1))) :
      (a + d) * normSq v ≤ rayleigh (sectorPath L s (inputWt x)).mat v := by
    apply rayleigh_scale_lower
    intro hv
    have he := clock_sector_separation hOne (sector_wt_pos x hx) s hs₀ hs₁ hc
    change a + 1 / (4 * (L : ℝ) ^ 2) ≤ groundEnergy (sectorPath L s (inputWt x)) hc at he
    exact (add_le_add le_rfl hscale).trans
      (he.trans (groundEnergy_le_rayleigh _ hc (unitVec v) hv))
  have hAll (v : Vector (LegalClockBasis n L)) (hv : IsNormalized v) :
      a ≤ rayleigh (sectorBlocks n L s) v := by
    apply block_rayleigh_lower s a v hv
    intro x
    by_cases hx : x = x₀
    · subst x
      rw [hz]
      exact rayleigh_scale_lower A.mat a _ (fun hw => groundEnergy_le_rayleigh A hc _ hw)
    · exact (mul_le_mul_of_nonneg_right (by linarith only [hd] : a ≤ a + d)
        (normSq_nonneg_aux _)).trans (hOther x hx _)
  have hAbove (v : Vector (LegalClockBasis n L)) (hv : IsNormalized v)
      (hov : (star z) ⬝ᵥ v = 0) :
      a + d ≤ rayleigh (sectorBlocks n L s) v := by
    apply block_rayleigh_lower s (a + d) v hv
    intro x
    by_cases hx : x = x₀
    · subst x
      rw [hz]
      let u : Vector (Fin (L + 1)) := fun t => v (x₀, t)
      have ho : (star ζ) ⬝ᵥ u = 0 := (hOrth v).symm.trans hov
      apply rayleigh_scale_lower
      intro hw
      have horthUnit : (star ζ) ⬝ᵥ unitVec u = 0 := by
        rw [unitVec, dotProduct_smul, ho, smul_zero]
      exact hsecond.trans
        (secondLowest_le_rayleigh_of_orth_ground A hclock ζ (unitVec u) hζ hw horthUnit)
    · exact hOther x hx _
  have hRay (v : Vector (LegalClockBasis n L)) :
      rayleigh H.mat (U *ᵥ v) = rayleigh (sectorBlocks n L s) v := by
    rw [← rayleigh_isometry U hU, hmat]
  let ξ := U *ᵥ z
  have hξn : IsNormalized ξ := (normSq_isometry U hU z).trans hzn
  have hξr : rayleigh H.mat ξ = a := (hRay z).trans hzr
  have hPull (v : Vector (LegalClockBasis n L)) :
      U *ᵥ (Uᴴ *ᵥ v) = v := by rw [mulVec_mulVec, hU', Matrix.one_mulVec]
  have hPullNorm (v : Vector (LegalClockBasis n L)) (hv : IsNormalized v) :
      IsNormalized (Uᴴ *ᵥ v) := by
    have h := normSq_isometry U hU (Uᴴ *ᵥ v)
    rw [hPull, show normSq v = 1 from hv] at h
    exact h.symm
  have hξ : IsGroundVector H ξ := by
    refine ⟨hξn, fun v hv => ?_⟩
    rw [hξr, ← hPull v, hRay]
    exact hAll (Uᴴ *ᵥ v) (hPullNorm v hv)
  have hLowest : groundEnergy H hh = a :=
    (rayleigh_of_groundVector H hh ξ hξ).symm.trans hξr
  obtain ⟨v, hv, hvo, hvBound⟩ := exists_low_rayleigh_orth H htwo ξ
  have hvo' : (star z) ⬝ᵥ (Uᴴ *ᵥ v) = 0 :=
    (dotProduct_star_mulVec_left U z v).trans hvo
  have hb := hAbove (Uᴴ *ᵥ v) (hPullNorm v hv) hvo'
  rw [← hRay, hPull] at hb
  have hNext := hb.trans hvBound
  refine ⟨hLowest, htwo, ?_⟩
  change d ≤ secondLowestEnergy H htwo - groundEnergy H hh
  rw [hLowest]
  linarith only [hNext]

/-- The explicit inverse-cubic lower bound of Lemma 3.12 on the full legal-clock path. -/
theorem source_legal_gap_cubic {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (s : ℝ)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    GapAtLeast (legalPath hL gates s) (1 / (6 * (L : ℝ) ^ 3)) := by
  obtain ⟨h, hg⟩ := (source_legal_energy_gap hL gates s hs₀ hs₁).2
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hpos : 0 < (L : ℝ) := zero_lt_one.trans_le hLr
  have hcompare : 1 / (6 * (L : ℝ) ^ 3) ≤ 1 / (6 * (L : ℝ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hLr (sq_nonneg (L : ℝ))]
  exact ⟨h, hcompare.trans hg⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
