/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockProjection
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryLegalGap
public import Qatlib.Papers.AdiabEquiv04.MainResults.Perturbation.SpectralPerturbation

@[expose] public section

/-!
# Geometrical spectral-gap transport with a coupling bound

The perturbation comparison behind [AharonovEtAl2007Adiabatic],
Lemma 4.7, applies to the amended clock penalty and the actual
legal gamma compression. The unpenalized physical coupling
bound remains an explicit hypothesis of the comparison.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.Perturbation

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- Lemma 3.17 transports the gap of the legal geometrical path given a physical coupling bound. -/
theorem geometry_full_gap_of_cross_bound {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (J K s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hJ : 2 * K < J) (hK : 0 ≤ K)
    (hcross : ∀ x y : Vector (Basis n R),
      |((star x) ⬝ᵥ ((geometryBasePath h C s).mat *ᵥ y)).re| ≤
        K * Real.sqrt (normSq x) * Real.sqrt (normSq y)) :
    GapAtLeast (geometryPath h C J s)
      (1 / (6 * (clockLength n R : ℝ) ^ 2) - K ^ 2 / (J - 2 * K)) := by
  let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
  let E := gammaEmbed hn C
  let A := geometryBasePath h C s
  let B := (repairedClockHamiltonian (R := R) hn).realSmul J
  let Eiso := gamma_embed_isometry hn C
  let d := 1 / (6 * (clockLength n R : ℝ) ^ 2)
  have hJ₀ : 0 ≤ J := by linarith
  obtain ⟨hS, hg⟩ := (geometry_legal_energy_gap h hL C s hs hs').2
  have hE : Function.Injective (legalWord (R := R) hn) :=
    fun _ _ he => (legalWordEquiv hn).injective (Subtype.ext he)
  have hH : 2 ≤ Fintype.card (Basis n R) :=
    hS.trans (Fintype.card_le_of_injective (legalWord hn) hE)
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
  have hu := lemma_3_17_ground_upper E Eiso A B J K hJ hK hS hH hvan hpos hcross
  have hl := perturbation_second_lower E Eiso A B J K hJ hK hS hH hvan hpos hcross
  change d ≤ secondLowestEnergy (restrict E A Eiso) hS -
    groundEnergy (restrict E A Eiso) (by omega) at hg
  refine ⟨hH, ?_⟩
  change d - K ^ 2 / (J - 2 * K) ≤
    secondLowestEnergy (A.add B) hH - groundEnergy (A.add B) (by omega)
  linarith only [hu, hl, hg]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
