/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabBounds06.MainResults.Twiddle
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.EigenRayleigh
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# The ground spectral band of a gapped Hamiltonian

The gap in [AharonovEtAl2007Adiabatic], Lemma 3.5, separates the last
ordered eigenvalue from every other eigenvalue. Unitary diagonalization
gives its rank-one projector and a complementary reduced resolvent with
operator norm at most the reciprocal gap. This supplies the pointwise
spectral-band data needed for the derivative estimates in Claim 3.9.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabBounds06.MainResults (BandData IsProj)
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- A positive lower bound on the gap gives a rank-one ground projection and
the complementary reduced resolvent, with that lower bound as the gap
parameter of the spectral-band data. -/
theorem ground_band_data_of_gap {n : ℕ} (H : Hamiltonian (Fin n))
    (h2 : 2 ≤ Fintype.card (Fin n)) (γ : ℝ) (hγ : 0 < γ)
    (hgap : γ ≤ spectralGap H h2) :
    ∃ D : BandData H.mat, D.m = 1 ∧ D.g = γ ∧ D.P.rank = 1 ∧
      ∀ j, D.lam j = groundEnergy H (by omega) := by
  classical
  let low : Fin (Fintype.card (Fin n)) := ⟨Fintype.card (Fin n) - 1, by omega⟩
  let j₀ : Fin n := (eigIdx (Fin n)).symm low
  let energy := H.herm.eigenvalues j₀
  have hground : energy = groundEnergy H (by omega) := by
    change H.herm.eigenvalues ((eigIdx (Fin n)).symm low) = _
    rw [eigenvalues_eq_eigenvalues₀, Equiv.apply_symm_apply]
    rfl
  have hsep (j : Fin n) (hj : j ≠ j₀) : γ ≤ H.herm.eigenvalues j - energy := by
    have hidx : eigIdx (Fin n) j ≠ low := fun h =>
      hj ((eigIdx (Fin n)).injective (h.trans (Equiv.apply_symm_apply _ _).symm))
    have hsecond := secondLowestEnergy_le_eigenvalues H h2 j hidx
    have hh : γ ≤ secondLowestEnergy H h2 - groundEnergy H (by omega) := hgap
    rw [hground]
    linarith
  let U := H.herm.eigenvectorUnitary
  let Φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U
  let e : Fin n → ℂ := fun j => H.herm.eigenvalues j
  let p : Fin n → ℂ := fun j => if j = j₀ then 1 else 0
  let r : Fin n → ℂ := fun j => if j = j₀ then 0 else (e j - (energy : ℂ))⁻¹
  let A₀ := Matrix.diagonal e
  let P₀ := Matrix.diagonal p
  let R₀ := Matrix.diagonal r
  have hA : H.mat = Φ A₀ := H.herm.spectral_theorem
  have he (j : Fin n) (hj : j ≠ j₀) : e j - (energy : ℂ) ≠ 0 := by
    change (↑(H.herm.eigenvalues j) : ℂ) - (energy : ℂ) ≠ 0
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hγ.trans_le (hsep j hj)))
  have hP₀ : P₀ * P₀ = P₀ := by
    change Matrix.diagonal p * Matrix.diagonal p = Matrix.diagonal p
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases hj : j = j₀ <;> simp [p, hj]
  have hPstar : star P₀ = P₀ := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = j₀ <;> simp [P₀, p, hi]
    · simp [P₀, hij, Ne.symm hij]
  have hP : IsProj (Φ P₀) := by
    refine ⟨by rw [← map_mul, hP₀], ?_⟩
    rw [← Matrix.star_eq_conjTranspose, ← map_star, hPstar]
  have hAP₀ : A₀ * P₀ = (energy : ℂ) • P₀ := by
    change Matrix.diagonal e * Matrix.diagonal p = (energy : ℂ) • Matrix.diagonal p
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext j
    by_cases hj : j = j₀ <;> simp [p, e, energy, hj]
  have hAP : H.mat * Φ P₀ = (energy : ℂ) • Φ P₀ := by
    have hh := congrArg Φ hAP₀
    rw [map_mul, map_smul, ← hA] at hh
    exact hh
  have hPA : Φ P₀ * H.mat = (energy : ℂ) • Φ P₀ := by
    have hh := congrArg Φ (Matrix.commute_diagonal p e).eq
    rw [map_mul, map_mul, ← hA] at hh
    exact hh.trans hAP
  have hQ₀ : 1 - P₀ = Matrix.diagonal (fun j => 1 - p j) := by
    change 1 - Matrix.diagonal p = Matrix.diagonal (fun j => 1 - p j)
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  have hshift : A₀ - (energy : ℂ) • 1 = Matrix.diagonal (fun j => e j - (energy : ℂ)) := by
    change Matrix.diagonal e - (energy : ℂ) • 1 =
      Matrix.diagonal (fun j => e j - (energy : ℂ))
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  have hQR₀ : (1 - P₀) * R₀ = R₀ := by
    rw [hQ₀]
    change Matrix.diagonal (fun j => 1 - p j) * Matrix.diagonal r = Matrix.diagonal r
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases hj : j = j₀ <;> simp [p, r, hj]
  have hR₀Q : R₀ * (1 - P₀) = R₀ := by
    rw [hQ₀, (Matrix.commute_diagonal r _).eq, ← hQ₀]
    exact hQR₀
  have hres₀ : (A₀ - (energy : ℂ) • 1) * R₀ = 1 - P₀ := by
    rw [hshift, hQ₀]
    change Matrix.diagonal (fun j => e j - (energy : ℂ)) * Matrix.diagonal r =
      Matrix.diagonal (fun j => 1 - p j)
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases hj : j = j₀
    · simp [p, r, hj]
    · simp [p, r, hj, he j hj]
  have hres₀' : R₀ * (A₀ - (energy : ℂ) • 1) = 1 - P₀ := by
    rw [hshift, (Matrix.commute_diagonal r _).eq, ← hshift]
    exact hres₀
  have hnR₀ : ‖R₀‖ ≤ 1 / γ := by
    change ‖Matrix.diagonal r‖ ≤ 1 / γ
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    by_cases hj : j = j₀
    · simpa [r, hj] using (one_div_nonneg.mpr hγ.le)
    · have hh : 0 < H.herm.eigenvalues j - energy := hγ.trans_le (hsep j hj)
      have hn : ‖e j - (energy : ℂ)‖ = H.herm.eigenvalues j - energy := by
        change ‖(↑(H.herm.eigenvalues j) : ℂ) - (energy : ℂ)‖ = _
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
      change ‖if j = j₀ then 0 else (e j - (energy : ℂ))⁻¹‖ ≤ 1 / γ
      rw [ite_eq_right hj, norm_inv, hn, ← one_div]
      exact one_div_le_one_div_of_le hγ (hsep j hj)
  let Uadj : unitaryGroup (Fin n) ℂ := star U
  have hn : ‖Φ R₀‖ ≤ 1 / γ := by
    change ‖(U : Matrix (Fin n) (Fin n) ℂ) * R₀ * (Uadj : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 / γ
    rw [CStarRing.norm_mul_coe_unitary _ Uadj, CStarRing.norm_coe_unitary_mul]
    exact hnR₀
  have hrank : (Φ P₀).rank = 1 := by
    change ((U : Matrix (Fin n) (Fin n) ℂ) * P₀ * (Uadj : Matrix (Fin n) (Fin n) ℂ)).rank = 1
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.UnitaryGroup.det_isUnit Uadj),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.UnitaryGroup.det_isUnit U)]
    change (Matrix.diagonal p).rank = 1
    rw [Matrix.rank_diagonal]
    let : Unique {i : Fin n // p i ≠ 0} :=
      { default := ⟨j₀, by simp [p]⟩
        uniq := fun i => by
          apply Subtype.ext
          by_contra hi
          exact i.property (ite_eq_right hi) }
    exact Fintype.card_unique
  let D : BandData H.mat :=
    { m := 1
      lam := fun _ => energy
      P := Φ P₀
      Pj := fun _ => Φ P₀
      Rhat := fun _ => Φ R₀
      g := γ
      hg := hγ
      P_proj := hP
      Pj_proj := fun _ => hP
      Pj_sum := by rw [Fin.sum_univ_one]
      Pj_orth := fun j k hj => (hj (Subsingleton.elim j k)).elim
      H_Pj := fun _ => hAP
      Pj_H := fun _ => hPA
      Rhat_left := fun _ => by
        have hh := congrArg Φ hQR₀
        rwa [map_mul, map_sub, map_one] at hh
      Rhat_right := fun _ => by
        have hh := congrArg Φ hR₀Q
        rwa [map_mul, map_sub, map_one] at hh
      Rhat_res := fun _ => by
        have hh := congrArg Φ hres₀
        rwa [map_mul, map_sub, map_smul, map_one, map_sub, map_one, ← hA] at hh
      Rhat_res' := fun _ => by
        have hh := congrArg Φ hres₀'
        rwa [map_mul, map_sub, map_smul, map_one, map_sub, map_one, ← hA] at hh
      Rhat_bound := fun _ => hn }
  exact ⟨D, rfl, rfl, hrank, fun _ => hground⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
