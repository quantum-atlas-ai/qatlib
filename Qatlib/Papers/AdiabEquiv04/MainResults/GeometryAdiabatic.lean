/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.AffineAdiabaticSweep
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryEvolution
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryPrintedGap
public import Qatlib.Papers.AdiabEquiv04.MainResults.HamiltonianRelabel
public import Qatlib.Papers.AdiabEquiv04.MainResults.HistoryDynamics

@[expose] public section

/-!
# Quantitative evolution on the geometrical Hamiltonian

[AharonovEtAl2007Adiabatic], Theorem 4.1 and Lemma 4.7, use
an affine interpolation on the full two-dimensional lattice.
An inverse-time affine estimate yields an explicit polynomial
duration for the geometrical path with the corrected local clock.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Papers.AdiabBounds06.MainResults (Uτ realGenerator)
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- An explicit inverse-time numerator for the geometrical path. -/
private theorem geometric_sweep_numerator (L : ℕ) (hL : 1 ≤ L) (d : ℝ) (hd : 0 ≤ d)
    (hD : d ≤ 3 * (L : ℝ)) :
    let γ := 1 / (12 * (L : ℝ) ^ 2)
    2 * (d / γ ^ 2) + (30 * d ^ 2 / γ ^ 3 + (2 * d / γ) * (d / γ ^ 2))
      ≤ 528768 * (L : ℝ) ^ 8 := by
  intro γ
  let D := 3 * (L : ℝ)
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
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

/-- The actual geometrical sweep prepares a terminal ground vector to any positive
tolerance in explicit polynomial time, for the source penalty and the corrected local clock. -/
theorem geometry_adiabatic_error {n R : ℕ} (h : 2 ≤ n) (hL : 10 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (p a T : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 < a)
    (hT : 528768 * (clockLength n R : ℝ) ^ 8 / a ≤ T) (χ : Vector (Basis n R))
    (hχ : IsGroundVector (geometryPath h C (geometryPrintedPenalty (clockLength n R) p) 1) χ) :
    PhaseClose (geometryEvolution h C (geometryPrintedPenalty (clockLength n R) p) T) χ a := by
  let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
  let L := clockLength n R
  let J := geometryPrintedPenalty L p
  let γ := 1 / (12 * (L : ℝ) ^ 2)
  let e := Fintype.equivFin (Basis n R)
  let V := basisRelabel e
  let A := geometryPath h C J 0
  let B := geometryPath h C J 1
  let A' := relabelHamiltonian e A
  let B' := relabelHamiltonian e B
  let H := fun s => (geometryPath h C J s).mat
  let K := fun s => (A'.path B' s).mat
  let d := ‖B'.mat - A'.mat‖
  have hL₁ : 1 ≤ L := by dsimp only [L]; omega
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL₁
  have hLpos : 0 < (L : ℝ) := zero_lt_one.trans_le hLr
  have hJ : 0 ≤ J := by dsimp only [J, geometryPrintedPenalty]; positivity
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hTpos : 0 < T := (by positivity : 0 < 528768 * (L : ℝ) ^ 8 / a).trans_le hT
  have hτ : -T ≠ 0 := neg_ne_zero.mpr hTpos.ne'
  have h2 : 2 ≤ Fintype.card (Fin (Fintype.card (Basis n R))) := by
    rw [← Fintype.card_congr e]
    exact (geometry_printed_gap h hL C p 0 hp hp' le_rfl (by norm_num)).1
  have hPath (s : ℝ) : relabelHamiltonian e (geometryPath h C J s) = A'.path B' s :=
    (congrArg (relabelHamiltonian e) (geometry_path_affine h C J s)).trans
      (relabel_hamiltonian_path e A B s)
  have hGap (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : γ ≤ spectralGap (A'.path B' s) h2 := by
    obtain ⟨_, hg⟩ := relabel_gap_at_least e _ γ (geometry_printed_gap h hL C p s hp hp' hs.1 hs.2)
    rwa [hPath s] at hg
  have hd : d ≤ 3 * (L : ℝ) :=
    (relabel_drive_norm_le e A B).trans ((geometry_drive_norm h C J).trans (by linarith))
  let g := geometryGamma hn C 0 (fun _ => 0)
  let x := Vᴴ *ᵥ g
  let y := Vᴴ *ᵥ χ
  have hX : V *ᵥ x = g := basis_relabel_lift e _
  have hY : V *ᵥ y = χ := basis_relabel_lift e _
  have hx : IsGroundVector (A'.path B' 0) x := by
    rw [← hPath 0]
    apply (relabel_ground_iff e _ x).2
    change IsGroundVector _ (V *ᵥ x)
    rw [hX]
    exact geometry_initial_ground h hL₁ C J hJ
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
    change (geometryPath h C J s).mat * basisRelabel e = basisRelabel e * (A'.path B' s).mat
    rw [← hPath s]
    exact relabel_hamiltonian_intertwines e _
  have hLift := schrodinger_history_error H K
    (geometry_path_continuous h C J) hK V hV (basis_relabel_isometry e) (-T) 0 1 x y z
  rw [hX, hY, Complex.ofReal_neg, mul_neg] at hLift
  change l2Dist (z • (orderedEvolution
      (fun s => (-(Complex.I * (T : ℂ))) • (geometryPath h C J s).mat) 0 1 *ᵥ g)) χ = _ at hLift
  dsimp only [g] at hLift
  rw [geometry_sweep_eq h C J T hTpos.ne'] at hLift
  have hScale : 528768 * (L : ℝ) ^ 8 / T ≤ a := by
    apply (div_le_iff₀ hTpos).2
    rw [mul_comm a]
    exact (div_le_iff₀ ha).1 hT
  refine ⟨z, hz, ?_⟩
  change l2Dist (z • geometryEvolution h C J T) χ ≤ a
  rw [hLift]
  unfold Uτ realGenerator at hErr
  simp only [Complex.ofReal_neg, mul_neg] at hErr
  rw [abs_neg, abs_of_pos hTpos] at hErr
  exact hErr.trans ((div_le_div_of_nonneg_right (geometric_sweep_numerator L hL₁ d (norm_nonneg _) hd)
    hTpos.le).trans hScale)

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
