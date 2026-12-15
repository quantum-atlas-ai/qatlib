/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabBounds06.MainResults.Twiddle
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryConstruction
public import Qatlib.Concepts.Linear.Sketches.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# The reduced resolvent of the clock Hamiltonian

For the estimate in [AharonovEtAl2007Adiabatic], Claim 3.9, the reduced
resolvent is the smooth inverse of the ground-energy shifted Hamiltonian
on the orthogonal complement of the ground projection. Adding the
projection before inversion gives a single matrix formula on the
gapped region. This formula is identified with the complementary
inverse in the spectral-band data. Ordered Weyl bounds control the
ground-energy derivative and preserve a positive gap locally.
-/

set_option autoImplicit false
noncomputable section

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ContDiff
open Qatlib.Foundations.OperatorErrors.OperatorError (l2_norm_one_le)
open Qatlib.Papers.AdiabBounds06.MainResults (BandData IsProj)
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
  (orderedHermitianValues ordered_hermitian_weyl_and_hoffman_wielandt)

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Add the projection to the shifted Hamiltonian before inversion, then
subtract the projection so the resulting resolvent vanishes on its range. -/
def reducedResolventOfProjection {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (A + P)⁻¹ - P

/-- A rank-one orthogonal projection contained in another rank-one
orthogonal projection agrees with it. -/
private theorem rank_one_projectors_eq {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) ℂ) (hP : IsProj P) (hQ : IsProj Q)
    (hPr : P.rank = 1) (hQr : Q.rank = 1) (hQP : Q * P = P) : Q = P := by
  have hincl : LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin := by
    have h : LinearMap.range (Q * P).mulVecLin ≤ LinearMap.range Q.mulVecLin := by
      rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    simpa only [hQP] using h
  have hrange : LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hincl (by
      change Q.rank ≤ P.rank
      rw [hPr, hQr])
  have hPQ : P * Q = Q := by
    ext i j
    let v : Fin n → ℂ := Pi.single j 1
    have hv : Q.mulVecLin v ∈ LinearMap.range P.mulVecLin := by
      rw [hrange]
      exact LinearMap.mem_range_self _ _
    obtain ⟨x, hx⟩ := hv
    change P *ᵥ x = Q *ᵥ v at hx
    have hfix : P *ᵥ (Q *ᵥ v) = Q *ᵥ v := by
      rw [← hx, Matrix.mulVec_mulVec, hP.1]
    rw [Matrix.mulVec_mulVec] at hfix
    change (P * Q) *ᵥ Pi.single j 1 = Q *ᵥ Pi.single j 1 at hfix
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hfix
    exact congrFun hfix i
  have hPQ' : P * Q = P := by
    simpa only [Matrix.conjTranspose_mul, hP.2, hQ.2] using congrArg Matrix.conjTranspose hQP
  exact hPQ.symm.trans hPQ'

/-- The shifted inverse formula agrees with the complementary inverse
for a single rank-one spectral band. It satisfies both inverse identities,
both projection annihilation identities, and the reciprocal gap bound. -/
theorem reduced_resolvent_of_rank_one_band {n : ℕ}
    (H P : Matrix (Fin n) (Fin n) ℂ) (e : ℝ) (D : BandData H)
    (hSingle : D.m = 1) (hRank : D.P.rank = 1) (hLam : ∀ j, D.lam j = e)
    (hP : IsProj P) (hPr : P.rank = 1) (hHP : H * P = (e : ℂ) • P) :
    let A := H - (e : ℂ) • 1
    let R := reducedResolventOfProjection A P
    IsUnit (A + P) ∧ A * R = 1 - P ∧ R * A = 1 - P ∧
      P * R = 0 ∧ R * P = 0 ∧ ‖R‖ ≤ 1 / D.g := by
  intro A R
  let j : Fin D.m := ⟨0, by omega⟩
  let r := D.Rhat j
  have hAP : A * P = 0 := by
    dsimp only [A]
    rw [sub_mul, Matrix.smul_mul, one_mul, hHP, sub_self]
  have hrA : r * A = 1 - D.P := by
    simpa only [hLam j] using D.Rhat_res' j
  have hDP : D.P * P = P := by
    have h := calc
      (1 - D.P) * P = (r * A) * P := by rw [hrA]
      _ = r * (A * P) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hAP, mul_zero]
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact h.symm
  have hEq : D.P = P := rank_one_projectors_eq P D.P hP D.P_proj hPr hRank hDP
  have hPj : D.Pj j = P := by
    rw [← hEq, ← D.Pj_sum, Finset.sum_eq_single j]
    · intro k _ hk
      have hkj : k = j := by
        apply Fin.ext
        have h := k.isLt
        change k.val = 0
        omega
      exact (hk hkj).elim
    · simp
  have hPA : P * A = 0 := by
    have hPH : P * H = (e : ℂ) • P := by
      simpa only [hPj, hLam j] using D.Pj_H j
    dsimp only [A]
    rw [mul_sub, Matrix.mul_smul, mul_one, hPH, sub_self]
  have hAr : A * r = 1 - P := by
    simpa only [hLam j, hEq] using D.Rhat_res j
  have hrA' : r * A = 1 - P := by simpa only [hEq] using hrA
  have hPr' : P * r = 0 := by simpa only [hEq] using D.P_mul_Rhat j
  have hrP : r * P = 0 := by simpa only [hEq] using D.Rhat_mul_P j
  let u : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    { val := A + P
      inv := r + P
      val_inv := by
        rw [add_mul, mul_add A, mul_add P, hAr, hAP, hPr', hP.1, add_zero, zero_add]
        abel
      inv_val := by
        rw [add_mul, mul_add r, mul_add P, hrA', hrP, hPA, hP.1, add_zero, zero_add]
        abel }
  have hR : R = r := by
    change (A + P)⁻¹ - P = r
    rw [Matrix.nonsing_inv_eq_ringInverse]
    change Ring.inverse (u : Matrix (Fin n) (Fin n) ℂ) - P = r
    rw [Ring.inverse_unit]
    change r + P - P = r
    abel
  rw [hR]
  exact ⟨u.isUnit, hAr, hrA', hPr', hrP, D.Rhat_bound j⟩

/-- The reduced resolvent is smooth at any point where the shifted
Hamiltonian plus its projection is invertible. -/
theorem reduced_resolvent_contDiffAt {n : ℕ}
    (A P : ℝ → Matrix (Fin n) (Fin n) ℂ) (s : ℝ)
    (hA : ContDiffAt ℝ ∞ A s) (hP : ContDiffAt ℝ ∞ P s) (hInv : IsUnit (A s + P s)) :
    ContDiffAt ℝ ∞ (fun u => reducedResolventOfProjection (A u) (P u)) s := by
  let B := fun u => A u + P u
  have hb : ContDiffAt ℝ ∞ B s := hA.add hP
  have hInv' : ContDiffAt ℝ ∞ Ring.inverse (B s) := by
    change ContDiffAt ℝ ∞ Ring.inverse (A s + P s)
    rw [← hInv.unit_spec]
    exact contDiffAt_ringInverse ℝ hInv.unit
  simp only [reducedResolventOfProjection, Matrix.nonsing_inv_eq_ringInverse]
  exact (hInv'.fun_comp s hb).sub hP

/-- The actual reduced clock Hamiltonian is affine with the endpoint
difference as its drive. -/
theorem reduced_clock_matrix_eq_affine (L : ℕ) (s : ℝ) :
    (HS0 L s).mat = S0Init L + s • (S0Final L - S0Init L) := by
  ext i j
  simp [HS0, Hamiltonian.path, Hamiltonian.add, Hamiltonian.realSmul, Matrix.smul_apply,
    Complex.real_smul]
  ring

/-- The common operator-norm drive bounds the Lipschitz constant of every
ordered eigenvalue of the reduced clock path. -/
private theorem clock_eigenvalues_lipschitz (L : ℕ) (j : Fin (Fintype.card (Fin (L + 1)))) :
    LipschitzWith ‖S0Final L - S0Init L‖₊
      (fun s => (HS0 L s).herm.eigenvalues₀ j) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h := (ordered_hermitian_weyl_and_hoffman_wielandt (Fin (L + 1))
    (HS0 L s).mat (HS0 L t).mat (HS0 L s).herm (HS0 L t).herm).1 j
  have hdiff : (HS0 L s).mat - (HS0 L t).mat = (s - t) • (S0Final L - S0Init L) := by
    rw [reduced_clock_matrix_eq_affine, reduced_clock_matrix_eq_affine, sub_smul]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_comm] at h
  simpa only [orderedHermitianValues, Real.dist_eq, coe_nnnorm] using h

/-- The reduced clock gap is continuous. A positive gap therefore remains
positive on a neighbourhood, including at an endpoint of the clock path. -/
theorem reduced_clock_gap_eventually_positive (L : ℕ) (h2 : 2 ≤ Fintype.card (Fin (L + 1)))
    (s : ℝ) (hgap : 0 < spectralGap (HS0 L s) h2) :
    ∀ᶠ t in 𝓝 s, 0 < spectralGap (HS0 L t) h2 := by
  let j₁ : Fin (Fintype.card (Fin (L + 1))) := ⟨Fintype.card (Fin (L + 1)) - 2, by omega⟩
  let j₀ : Fin (Fintype.card (Fin (L + 1))) := ⟨Fintype.card (Fin (L + 1)) - 1, by omega⟩
  have hcont : Continuous (fun t => spectralGap (HS0 L t) h2) :=
    (clock_eigenvalues_lipschitz L j₁).continuous.sub (clock_eigenvalues_lipschitz L j₀).continuous
  exact hcont.continuousAt (Ioi_mem_nhds hgap)

/-- Weyl's estimate bounds the derivative of the actual ground energy by
the affine drive norm. Thus the derivative after subtracting that energy
has operator norm at most twice the drive norm. -/
theorem reduced_clock_shift_hasDerivAt (L : ℕ) (h2 : 2 ≤ Fintype.card (Fin (L + 1)))
    (s eDot : ℝ) (he : HasDerivAt (fun t => groundEnergy (HS0 L t) (by omega)) eDot s) :
    let B := S0Final L - S0Init L
    let Adot := B - (eDot : ℂ) • 1
    HasDerivAt (fun t => (HS0 L t).mat - (groundEnergy (HS0 L t) (by omega) : ℂ) • 1) Adot s ∧
      ‖Adot‖ ≤ 2 * ‖B‖ := by
  intro B Adot
  let j : Fin (Fintype.card (Fin (L + 1))) := ⟨Fintype.card (Fin (L + 1)) - 1, by omega⟩
  have heNorm : ‖eDot‖ ≤ ‖B‖ := by
    simpa only [coe_nnnorm] using he.le_of_lipschitz (clock_eigenvalues_lipschitz L j)
  have hH : HasDerivAt (fun t => (HS0 L t).mat) B s := by
    simp_rw [reduced_clock_matrix_eq_affine]
    simpa using ((hasDerivAt_id s).smul_const B).const_add (S0Init L)
  have hE := he.ofReal_comp.smul_const (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
  refine ⟨hH.sub hE, ?_⟩
  change ‖B - (eDot : ℂ) • (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)‖ ≤ _
  calc
    _ ≤ ‖B‖ + ‖(eDot : ℂ) • (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖B‖ + ‖B‖ := by
      rw [norm_smul, Complex.norm_real]
      exact add_le_add le_rfl
        ((mul_le_of_le_one_right (norm_nonneg eDot) l2_norm_one_le).trans heNorm)
    _ = _ := by ring

end Qatlib.Papers.AdiabEquiv04.MainResults
