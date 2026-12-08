/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeGroundBounds
public import Qatlib.Papers.AdiabEquiv04.MainResults.FiniteSecondPerturbation

@[expose] public section

/-!
# Transfer a legal-clock spectral gap to the three-local physical path

For [AharonovEtAl2007Adiabatic], Claim 3.16 and Lemmas 3.17–3.18,
printed pp. 18–19, the isometric restriction has precisely the
five-local legal-clock matrix. If this matrix has a gap lower bound,
the three-local physical gap loses at most the stated perturbation.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Applying the legal coordinate projection to the included basis has no effect. -/
private theorem legal_projection_mul_embed (n L : ℕ) :
    legalClockProj n L * legalClockEmbed n L = legalClockEmbed n L := by
  ext x t
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · by_cases he : x = legalClockCoord n L t
    · subst x
      have hl : legalClockProp n L (legalClockCoord n L t) := ⟨t.2, rfl⟩
      simp [legalClockProj, basisProj, legalClockEmbed, hl]
    · simp [legalClockProj, basisProj, legalClockEmbed, he]
  · intro y _ hy
    simp [legalClockProj, basisProj, Ne.symm hy]
  · simp

/-- Compressing first and then using the legal isometry gives the same restricted matrix. -/
private theorem embed_compress (n L : ℕ) (A : Hamiltonian (TotalBasis n L)) :
    (legalClockEmbed n L)ᴴ * compress (legalClockProp n L) A * legalClockEmbed n L =
      (restrict (legalClockEmbed n L) A (legal_clock_embed_isometry n L)).mat := by
  let V := legalClockEmbed n L
  let P := legalClockProj n L
  have hPV : P * V = V := legal_projection_mul_embed n L
  have hV : Vᴴ * P = Vᴴ := by
    have h := congrArg Matrix.conjTranspose hPV
    rw [Matrix.conjTranspose_mul, (legalClockProj_isHermitian n L).eq] at h
    exact h
  change Vᴴ * (P * A.mat * P) * V = Vᴴ * A.mat * V
  calc
    _ = (Vᴴ * P) * A.mat * (P * V) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV, hPV]

/-- Claim 3.16 identifies the legal coordinates of the unpenalized three-local restriction. -/
theorem source_three_restrict_eq {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (s : ℝ) :
    restrict (legalClockEmbed n L) (sourcePathThree n L hL gates 0 s)
      (legal_clock_embed_isometry n L) =
    restrict (legalClockEmbed n L) (sourcePath n L hL gates s)
      (legal_clock_embed_isometry n L) := by
  have h := congrArg (fun M =>
    (legalClockEmbed n L)ᴴ * M * legalClockEmbed n L) (source_three_compression hL gates 0 s)
  simp only [embed_compress] at h
  have ham_eq (A B : Hamiltonian (LegalClockBasis n L)) (hm : A.mat = B.mat) : A = B := by
    cases A
    cases B
    simp_all
  exact ham_eq _ _ h

/-- The second-lowest physical three-local eigenvalue satisfies the lower inequality in Lemma 3.17. -/
theorem source_three_second_lower {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (J s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hJ : 2 * ((n : ℝ) + 2 * L) < J) :
    let K := (n : ℝ) + 2 * L
    let H := sourcePathThree n L hL gates J s
    let S := restrict (legalClockEmbed n L) (sourcePath n L hL gates s)
      (legal_clock_embed_isometry n L)
    secondLowestEnergy S (legal_clock_card_ge_two n L hL) - K ^ 2 / (J - 2 * K) ≤
      secondLowestEnergy H (total_clock_card_ge_two n L hL) := by
  intro K H S
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hJ₀ : 0 ≤ J := by change 2 * K < J at hJ; linarith
  let A := sourcePathThree n L hL gates 0 s
  let B := Jclock n L hL J
  have h := perturbation_second_lower (legalClockEmbed n L) (legal_clock_embed_isometry n L)
    A B J K hJ hK (legal_clock_card_ge_two n L hL) (total_clock_card_ge_two n L hL)
    (weighted_clock_annihilates_legal hL J) (weighted_illegal_clock_energy hL J hJ₀)
    (source_three_cross_bound hL gates s hs₀ hs₁)
  have hA : restrict (legalClockEmbed n L) A (legal_clock_embed_isometry n L) = S :=
    source_three_restrict_eq hL gates s
  have hH : A.add B = H := source_three_add_penalty hL gates J s
  rw [hA, hH] at h
  exact h

/-- Lemma 3.18's perturbation step transfers a lower bound on the physical legal-clock gap. -/
theorem source_three_gap_transfer {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (J s γ : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hJ : 2 * ((n : ℝ) + 2 * L) < J)
    (hlegal : GapAtLeast (restrict (legalClockEmbed n L) (sourcePath n L hL gates s)
      (legal_clock_embed_isometry n L)) γ) :
    GapAtLeast (sourcePathThree n L hL gates J s)
      (γ - ((n : ℝ) + 2 * L) ^ 2 / (J - 2 * ((n : ℝ) + 2 * L))) := by
  obtain ⟨_, hlegal⟩ := hlegal
  let hS := legal_clock_card_ge_two n L hL
  let hH := total_clock_card_ge_two n L hL
  let A := restrict (legalClockEmbed n L) (sourcePath n L hL gates s) (legal_clock_embed_isometry n L)
  let H := sourcePathThree n L hL gates J s
  let K := (n : ℝ) + 2 * L
  have hu := (source_three_ground_bounds hL gates J s hs₀ hs₁ hJ).2
  rw [source_three_restrict_eq hL gates s] at hu
  have hb := source_three_second_lower hL gates J s hs₀ hs₁ hJ
  change groundEnergy H (by omega) ≤ groundEnergy A (by omega) at hu
  change secondLowestEnergy A hS - K ^ 2 / (J - 2 * K) ≤ secondLowestEnergy H hH at hb
  change γ ≤ secondLowestEnergy A hS - groundEnergy A (by omega) at hlegal
  refine ⟨hH, ?_⟩
  change γ - K ^ 2 / (J - 2 * K) ≤ secondLowestEnergy H hH - groundEnergy H (by omega)
  linarith

/-- A sufficiently large penalty retains at least half of a positive legal-clock gap. -/
theorem source_three_gap_half {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (J s γ : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 < γ)
    (hJ : 2 * ((n : ℝ) + 2 * L) + 2 * ((n : ℝ) + 2 * L) ^ 2 / γ ≤ J)
    (hlegal : GapAtLeast (restrict (legalClockEmbed n L) (sourcePath n L hL gates s)
      (legal_clock_embed_isometry n L)) γ) :
    GapAtLeast (sourcePathThree n L hL gates J s) (γ / 2) := by
  let K := (n : ℝ) + 2 * L
  change 2 * K + 2 * K ^ 2 / γ ≤ J at hJ
  have hL' : (0 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hL)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hp : 0 < 2 * K ^ 2 / γ := by positivity
  have hJ' : 2 * K < J := by linarith
  have hsmall : K ^ 2 / (J - 2 * K) ≤ γ / 2 := by
    have hd : 0 < J - 2 * K := sub_pos.mpr hJ'
    have he : 2 * K ^ 2 / γ ≤ J - 2 * K := by linarith
    have hh := (div_le_iff₀ hγ).1 he
    apply (div_le_iff₀ hd).2
    linarith only [hh, show γ / 2 * (J - 2 * K) = (J - 2 * K) * γ / 2 by ring]
  obtain ⟨hH, hh⟩ := source_three_gap_transfer hL gates J s γ hs₀ hs₁ hJ' hlegal
  exact ⟨hH, (show γ / 2 ≤ γ - K ^ 2 / (J - 2 * K) by linarith).trans hh⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
