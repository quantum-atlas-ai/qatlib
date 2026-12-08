/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryPrintedGap
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryLegalEndpoints
public import Qatlib.Papers.AdiabEquiv04.MainResults.FinitePerturbationOverlap
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockOverlapDistance

@[expose] public section

/-!
# The physical geometrical history error at the printed clock weight

For [AharonovEtAl2007Adiabatic], Lemma 4.7, the legal final
ground vector lifts to the normalized physical history. The
perturbation overlap bound yields the stated distance from a
full-space ground vector at the printed clock weight.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The finite perturbation overlap estimate with the actual physical normalized history. -/
theorem geometry_final_ground_overlap {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (J : ℝ)
    (hJ : 2 * ((n : ℝ) + 2 * clockLength n R) < J) :
    let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
    let K := (n : ℝ) + 2 * clockLength n R
    let d := 1 / (6 * (clockLength n R : ℝ) ^ 2)
    ∃ χ : Vector (Basis n R), IsGroundVector (geometryPath h C J 1) χ ∧
      1 - K ^ 2 / (d * (J - 2 * K)) ≤ Complex.normSq (innerVec (geometryHistory hn C) χ) := by
  intro hn K d
  let E := gammaEmbed hn C
  let A := geometryBasePath h C 1
  let B := (repairedClockHamiltonian (R := R) hn).realSmul J
  let Eiso := gamma_embed_isometry hn C
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hJ₀ : 0 ≤ J := by change 2 * K < J at hJ; linarith
  have hd : 0 < d := by
    have hL₀ : (0 : ℝ) < clockLength n R := by
      exact_mod_cast (show 0 < clockLength n R by omega)
    dsimp only [d]
    positivity
  obtain ⟨hS, hg⟩ := (geometry_legal_energy_gap h hL C 1 (by norm_num) le_rfl).2
  have hWord : Function.Injective (legalWord (R := R) hn) :=
    fun _ _ he => (legalWordEquiv hn).injective (Subtype.ext he)
  have hH : 2 ≤ Fintype.card (Basis n R) :=
    hS.trans (Fintype.card_le_of_injective (legalWord hn) hWord)
  have hvan (v : Vector (HistoryCoord n R)) : B.mat *ᵥ (E *ᵥ v) = 0 := by
    change ((J : ℂ) • (repairedClockHamiltonian (R := R) hn).mat) *ᵥ (E *ᵥ v) = _
    rw [smul_mulVec, geometry_gamma_clock_zero hn C, smul_zero]
  have hpos (v : Vector (Basis n R)) (hv : IsNormalized v) (ho : Eᴴ *ᵥ v = 0) :
      J ≤ rayleigh B.mat v := by
    have hb := geometry_gamma_clock_complement hn C v ho
    rw [show normSq v = 1 from hv] at hb
    change J ≤ rayleigh ((J : ℂ) • (repairedClockHamiltonian (R := R) hn).mat) v
    rw [rayleigh_real_smul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hJ₀
  let z := zeroInputLift (n := n) (R := R) (geometryUniformClock (clockLength n R))
  have hz : IsGroundVector (restrict E A Eiso) z := (geometry_legal_final_ground h hL C).1
  have hzη : E *ᵥ z = geometryHistory hn C := (geometry_legal_final_ground h hL C).2.1
  have hγ : d ≤ spectralGap (restrict E A Eiso) hS := hg
  obtain ⟨χ, hχ, hoverlap⟩ := perturbation_ground_overlap E Eiso A B J K hJ hK hS hH hvan hpos
    (geometry_cross_bound h hL C 1 (by norm_num) le_rfl) z hz (hd.trans_le hγ)
  have hden : 0 < J - 2 * K := by exact sub_pos.mpr hJ
  have hfrac : K ^ 2 / (spectralGap (restrict E A Eiso) hS * (J - 2 * K)) ≤
      K ^ 2 / (d * (J - 2 * K)) :=
    div_le_div_of_nonneg_left (sq_nonneg K) (mul_pos hd hden)
      (mul_le_mul_of_nonneg_right hγ hden.le)
  rw [hzη] at hoverlap
  exact ⟨χ, hχ, (sub_le_sub_left hfrac 1).trans hoverlap⟩

/-- Lemma 4.7's final full-space ground vector is within epsilon of the physical history up to phase. -/
theorem geometry_printed_history_error {n R : ℕ} (h : 2 ≤ n) (hL : 10 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
    ∃ (χ : Vector (Basis n R)) (z : ℂ),
      IsGroundVector (geometryPath h C (geometryPrintedPenalty (clockLength n R) ε) 1) χ ∧
      Complex.normSq z = 1 ∧ l2Dist (geometryHistory hn C) (z • χ) ≤ ε := by
  intro hn
  let L := (clockLength n R : ℝ)
  let K := (n : ℝ) + 2 * L
  let J := geometryPrintedPenalty (clockLength n R) ε
  let d := 1 / (6 * L ^ 2)
  have hL' : 1 ≤ clockLength n R := by omega
  have hp : 0 < L := by
    change (0 : ℝ) < (clockLength n R : ℝ)
    exact_mod_cast (show 0 < clockLength n R by omega)
  have hKp : 0 < K := by dsimp only [K]; positivity
  have hLarge : 2 * K + 12 * L ^ 2 * K ^ 2 ≤ J := geometry_printed_penalty_large hL ε hε hε'
  have hJ : 2 * K < J := by
    linarith only [hLarge, show 0 < 12 * L ^ 2 * K ^ 2 by positivity]
  have hbase : 2 * K + 12 * L ^ 2 * K ^ 2 ≤ L ^ 6 := by
    simpa only [geometryPrintedPenalty, one_pow, inv_one, one_mul] using
      geometry_printed_penalty_large hL 1 (by norm_num) le_rfl
  have hε₂ : ε ^ 2 ≤ 1 := by
    nlinarith only [hε', mul_nonneg hε.le (sub_nonneg.mpr hε')]
  have hScaled : ε ^ 2 * J = L ^ 6 := by
    change ε ^ 2 * ((ε ^ 2)⁻¹ * L ^ 6) = L ^ 6
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : ε ^ 2 ≠ 0), one_mul]
  have hraw : 12 * L ^ 2 * K ^ 2 ≤ ε ^ 2 * (J - 2 * K) := by
    nlinarith only [hbase, hScaled, mul_le_mul_of_nonneg_left hε₂ (by positivity : 0 ≤ 2 * K)]
  have hdelta : 2 * (K ^ 2 / (d * (J - 2 * K))) ≤ ε ^ 2 := by
    have hden : 0 < J - 2 * K := sub_pos.mpr hJ
    rw [← mul_div_assoc, div_le_iff₀ (by dsimp only [d]; positivity)]
    have hform : ε ^ 2 * (d * (J - 2 * K)) = (ε ^ 2 * (J - 2 * K)) / (6 * L ^ 2) := by
      dsimp only [d]
      ring
    rw [hform, le_div_iff₀ (by positivity)]
    nlinarith only [hraw]
  obtain ⟨χ, hχ, hOverlap⟩ := geometry_final_ground_overlap h hL' C J hJ
  have hη := (geometry_legal_final_ground h hL' C).2.2
  obtain ⟨z, hz, hdist⟩ := overlap_phase_distance_sq (geometryHistory hn C) χ hη hχ.1
  have hsq : l2Dist (geometryHistory hn C) (z • χ) ^ 2 ≤ ε ^ 2 := by
    change 1 - K ^ 2 / (d * (J - 2 * K)) ≤ Complex.normSq (innerVec (geometryHistory hn C) χ) at hOverlap
    linarith only [hdist, hOverlap, hdelta]
  exact ⟨χ, z, hχ, hz, le_of_sq_le_sq hsq hε.le⟩

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
