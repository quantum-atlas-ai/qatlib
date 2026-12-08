/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.AffineAdiabaticSweep
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeDrive
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeEvolution
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeInitial
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeSpectral
public import Qatlib.Papers.AdiabEquiv04.MainResults.HamiltonianRelabel
public import Qatlib.Papers.AdiabEquiv04.MainResults.HistoryDynamics

@[expose] public section

/-!
# Quantitative evolution on the original three-local Hamiltonian

[AharonovEtAl2007Adiabatic], Theorem 3.15, printed p. 20, uses the
prescribed penalty throughout the physical evolution. The inverse-time
affine estimate, combined with the inverse-square legal gap, gives
an explicit polynomial duration for preparing the terminal ground state.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Papers.AdiabBounds06.MainResults (Uτ realGenerator)
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The stronger legal-clock gap also survives at the source's prescribed penalty. -/
theorem source_three_square_gap {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (p s : ℝ)
    (hp : 0 < p) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hwidth : n ≤ 2 * L)
    (hSize : 200 * p ^ 2 ≤ (L : ℝ)) :
    GapAtLeast (sourcePathThree n L hL gates ((p ^ 2)⁻¹ * (L : ℝ) ^ 6) s)
      (1 / (12 * (L : ℝ) ^ 2)) := by
  let c : ℝ := (L : ℝ) / 6
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hLpos : 0 < (L : ℝ) := zero_lt_one.trans_le hLr
  have hc : 0 < c := by dsimp only [c]; positivity
  have hRec : 32 / c ≤ 192 := by
    apply (div_le_iff₀ hc).2
    dsimp only [c]
    linarith only [hLr]
  have hSize' : p ^ 2 * (8 + 32 / c) ≤ (L : ℝ) := by
    have hsum : 8 + 32 / c ≤ 200 := by linarith only [hRec]
    exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg p)).trans (by simpa only [mul_comm] using hSize)
  have hQuot : c / (L : ℝ) ^ 3 = 1 / (6 * (L : ℝ) ^ 2) := by
    dsimp only [c]
    field_simp [hLpos.ne']
  have hLegal : GapAtLeast (legalPath hL gates s) (c / (L : ℝ) ^ 3) := by
    rw [hQuot]
    exact (source_legal_energy_gap hL gates s hs₀ hs₁).2
  have hg := source_three_printed_penalty_gap hL gates p c s hp hc hs₀ hs₁ hwidth hSize' hLegal
  rw [hQuot, div_div] at hg
  convert hg using 1
  ring

/-- An explicit inverse-time numerator for the printed three-local path. -/
private theorem three_sweep_numerator (L : ℕ) (hL : 2 ≤ L) (d : ℝ) (hd : 0 ≤ d)
    (hD : d ≤ 8 * (L : ℝ)) :
    let γ := 1 / (12 * (L : ℝ) ^ 2)
    2 * (d / γ ^ 2) + (30 * d ^ 2 / γ ^ 3 + (2 * d / γ) * (d / γ ^ 2))
      ≤ 3760128 * (L : ℝ) ^ 8 := by
  intro γ
  let D := 8 * (L : ℝ)
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hLpos : 0 < (L : ℝ) := zero_lt_one.trans_le hLr
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hγ1 : γ ≤ 1 := by
    dsimp only [γ]
    apply (div_le_iff₀ (by positivity : 0 < 12 * (L : ℝ) ^ 2)).2
    nlinarith only [hLr, sq_nonneg ((L : ℝ) - 1)]
  have hγ₂ : γ ^ 3 ≤ γ ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg γ) hγ1
  have hD1 : 1 ≤ D := by dsimp only [D]; linarith
  have hD₂ : D ≤ D ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hD1 (zero_le_one.trans hD1)]
  have hdd : d ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hd hD 2
  have hterm : d / γ ^ 2 ≤ D ^ 2 / γ ^ 3 :=
    (div_le_div_of_nonneg_right (hD.trans hD₂) (by positivity)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hγ₂)
  have hprod : (2 * d / γ) * (d / γ ^ 2) = 2 * d ^ 2 / γ ^ 3 := by
    field_simp [hγ.ne']
  rw [hprod]
  calc
    _ ≤ 2 * (D ^ 2 / γ ^ 3) + (30 * D ^ 2 / γ ^ 3 + 2 * D ^ 2 / γ ^ 3) := by gcongr
    _ = _ := by
      dsimp only [D, γ]
      field_simp [hLpos.ne']
      ring

/-- For the actual prescribed-penalty path and any chosen true terminal ground
vector, an explicit finite duration suffices for phase-adjusted state accuracy. -/
theorem source_three_adiabatic_error {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (p a T : ℝ) (hp : 0 < p) (ha : 0 < a) (hwidth : n ≤ 2 * L)
    (hSize : 200 * p ^ 2 ≤ (L : ℝ)) (hT : 3760128 * (L : ℝ) ^ 8 / a ≤ T)
    (χ : Vector (TotalBasis n L))
    (hχ : IsGroundVector
      (sourcePathThree n L hL gates ((p ^ 2)⁻¹ * (L : ℝ) ^ 6) 1) χ) :
    PhaseClose (sourceThreeEvolution n L hL gates ((p ^ 2)⁻¹ * (L : ℝ) ^ 6) T) χ a := by
  let J := (p ^ 2)⁻¹ * (L : ℝ) ^ 6
  let γ := 1 / (12 * (L : ℝ) ^ 2)
  let N := Fintype.card (TotalBasis n L)
  let e : TotalBasis n L ≃ Fin N := Fintype.equivFin _
  let V := basisRelabel e
  let A := Hinit3 n L hL J
  let B := sourceFinalThree n L hL gates J
  let A' := relabelHamiltonian e A
  let B' := relabelHamiltonian e B
  let H := fun s => (sourcePathThree n L hL gates J s).mat
  let K := fun s => (A'.path B' s).mat
  let d := ‖B'.mat - A'.mat‖
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hTpos : 0 < T := (by positivity : 0 < 3760128 * (L : ℝ) ^ 8 / a).trans_le hT
  have hτ : -T ≠ 0 := neg_ne_zero.mpr hTpos.ne'
  have h2 : 2 ≤ Fintype.card (Fin N) := by
    rw [← Fintype.card_congr e]
    exact total_clock_card_ge_two n L hL
  have hWidth : (n : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hwidth
  have hPath (s : ℝ) : relabelHamiltonian e (sourcePathThree n L hL gates J s) = A'.path B' s :=
    relabel_hamiltonian_path e A B s
  have hGap (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : γ ≤ spectralGap (A'.path B' s) h2 := by
    obtain ⟨_, h⟩ := relabel_gap_at_least e _ γ
      (source_three_square_gap hL gates p s hp hs.1 hs.2 hwidth hSize)
    rwa [hPath s] at h
  have hA : sourcePathThree n L hL gates J 0 = A := by
    unfold sourcePathThree Hamiltonian.path Hamiltonian.add Hamiltonian.realSmul
    simp [A]
  have hB : sourcePathThree n L hL gates J 1 = B := by
    unfold sourcePathThree Hamiltonian.path Hamiltonian.add Hamiltonian.realSmul
    simp [B]
  have hd : d ≤ 8 * (L : ℝ) := by
    have h := relabel_drive_norm_le e A B
    have h' := source_three_drive_norm hL gates J
    unfold sourceThreeDrive at h'
    rw [hA, hB] at h'
    change d ≤ ‖B.mat - A.mat‖ at h
    linarith only [h, h', hWidth]
  let x := Vᴴ *ᵥ zeroTotal n L
  let y := Vᴴ *ᵥ χ
  have hX : V *ᵥ x = zeroTotal n L := basis_relabel_lift e _
  have hY : V *ᵥ y = χ := basis_relabel_lift e _
  have hxPhys : IsGroundVector (sourcePathThree n L hL gates J 0) (zeroTotal n L) := by
    rw [← gamma_zero n L gates]
    exact (source_three_initial_ground hL gates J hJ).1
  have hx : IsGroundVector (A'.path B' 0) x := by
    rw [← hPath 0]
    apply (relabel_ground_iff e _ x).2
    change IsGroundVector _ (V *ᵥ x)
    rwa [hX]
  have hy : IsGroundVector (A'.path B' 1) y := by
    rw [← hPath 1]
    apply (relabel_ground_iff e _ y).2
    change IsGroundVector _ (V *ᵥ y)
    rwa [hY]
  obtain ⟨z, hz, hErr⟩ := affine_sweep_phase_error A' B' h2 (-T) γ hτ hγ hGap x y hx hy
  have hK : Continuous K := by
    change Continuous (fun s => (A'.path B' s).mat)
    simp_rw [affine_matrix_eq]
    fun_prop
  have hV (s : ℝ) : H s * V = V * K s := by
    change (sourcePathThree n L hL gates J s).mat * basisRelabel e = basisRelabel e * (A'.path B' s).mat
    rw [← hPath s]
    exact relabel_hamiltonian_intertwines e _
  have hLift := schrodinger_history_error H K
    (source_three_path_continuous hL gates J) hK V hV (basis_relabel_isometry e)
    (-T) 0 1 x y z
  rw [hX, hY, Complex.ofReal_neg, mul_neg, source_three_sweep_eq hL gates J T hTpos.ne'] at hLift
  have hScale : 3760128 * (L : ℝ) ^ 8 / T ≤ a := by
    apply (div_le_iff₀ hTpos).2
    rw [mul_comm a]
    exact (div_le_iff₀ ha).1 hT
  refine ⟨z, hz, ?_⟩
  rw [hLift]
  unfold Uτ realGenerator at hErr
  simp only [Complex.ofReal_neg, mul_neg] at hErr
  rw [abs_neg, abs_of_pos hTpos] at hErr
  exact hErr.trans ((div_le_div_of_nonneg_right (three_sweep_numerator L hL d (norm_nonneg _) hd)
    hTpos.le).trans hScale)

end Qatlib.Papers.AdiabEquiv04.MainResults
