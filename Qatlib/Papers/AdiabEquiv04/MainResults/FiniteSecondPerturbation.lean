/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.Perturbation.SpectralPerturbationSharp

@[expose] public section

/-!
# Second-energy perturbation for a penalized finite-dimensional subspace

The minimax step in [AharonovEtAl2007Adiabatic], Lemma 3.17,
printed p. 19, uses a test vector in the bottom two eigencoordinates
orthogonal to an included restricted ground vector. It gives the
second-energy lower bound with error K²/(J−2K).
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.Perturbation

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The lowest two eigenvectors admit a normalized combination orthogonal to any fixed vector. -/
theorem exists_low_rayleigh_orth {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Hamiltonian ι) (hι : 2 ≤ Fintype.card ι) (z : Vector ι) :
    ∃ v : Vector ι, IsNormalized v ∧ (star z) ⬝ᵥ v = 0 ∧
      rayleigh H.mat v ≤ secondLowestEnergy H hι := by
  let j₀ : ι := (eigIdx ι).symm ⟨Fintype.card ι - 1, by omega⟩
  let j₁ : ι := (eigIdx ι).symm ⟨Fintype.card ι - 2, by omega⟩
  have hd : j₀ ≠ j₁ := by
    intro he
    have he' := congrArg (fun j : ι => (eigIdx ι j).val) he
    simp only [j₀, j₁, Equiv.apply_symm_apply] at he'
    omega
  have he₀ : H.herm.eigenvalues j₀ = groundEnergy H (by omega) := by
    rw [eigenvalues_eq_eigenvalues₀]
    simp [j₀, groundEnergy, eigvals]
  have he₁ : H.herm.eigenvalues j₁ = secondLowestEnergy H hι := by
    rw [eigenvalues_eq_eigenvalues₀]
    simp [j₁, secondLowestEnergy, eigvals]
  let U : Matrix ι ι ℂ := H.herm.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      (mem_unitaryGroup_iff'.mp H.herm.eigenvectorUnitary.2)
  let c₀ := (star z) ⬝ᵥ (U *ᵥ basisKet j₀)
  let c₁ := (star z) ⬝ᵥ (U *ᵥ basisKet j₁)
  have hw : ∃ w : Vector ι, w ≠ 0 ∧ (star z) ⬝ᵥ (U *ᵥ w) = 0 ∧
      ∀ j : ι, j ≠ j₀ → j ≠ j₁ → w j = 0 := by
    by_cases hc : c₀ = 0
    · refine ⟨basisKet j₀, ?_, hc, fun j hj _ => ?_⟩
      · intro hn
        have he := congrFun hn j₀
        simp [basisKet] at he
      · simp [basisKet, hj]
    · let w : Vector ι := c₁ • basisKet j₀ - c₀ • basisKet j₁
      refine ⟨w, ?_, ?_, ?_⟩
      · intro hn
        have he := congrFun hn j₁
        simp [w, basisKet, Ne.symm hd, hc] at he
      · dsimp only [w]
        rw [mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul]
        change c₁ * c₀ - c₀ * c₁ = 0
        ring
      · intro j h₀ h₁
        simp [w, basisKet, h₀, h₁]
  obtain ⟨w, hw₀, hwOrth, hwSupport⟩ := hw
  let v := U *ᵥ unitVec w
  have hn : IsNormalized v := by
    change normSq (U *ᵥ unitVec w) = 1
    rw [normSq_isometry U hU]
    exact normSq_unitVec hw₀
  have hvOrth : (star z) ⬝ᵥ v = 0 := by
    dsimp only [v, unitVec]
    rw [mulVec_smul, dotProduct_smul, hwOrth, smul_zero]
  have vCoeff (j : ι) : ((star (eigVec H.mat H.herm j)) ⬝ᵥ v) = unitVec w j := by
    have h := congrFun (isometry_mulVec_mulVec U hU (unitVec w)) j
    change (Uᴴ *ᵥ v) j = unitVec w j at h
    rw [← Matrix.star_eq_conjTranspose U] at h
    exact (star_unitary_mulVec_apply H.mat H.herm v j).symm.trans h
  refine ⟨v, hn, hvOrth, ?_⟩
  let b := secondLowestEnergy H hι
  change ((star v) ⬝ᵥ (H.mat *ᵥ v)).re ≤ b
  rw [rayleigh_spectral H.mat H.herm]
  have hparse := parseval_eigVec H.mat H.herm v
  have hSum : b = ∑ j, b * Complex.normSq ((star (eigVec H.mat H.herm j)) ⬝ᵥ v) := by
    rw [← Finset.mul_sum, hparse]
    change b = b * normSq v
    rw [show normSq v = 1 from hn, mul_one]
  rw [hSum]
  apply Finset.sum_le_sum
  intro j _
  by_cases h₀ : j = j₀
  · subst j
    rw [he₀]
    exact mul_le_mul_of_nonneg_right (groundEnergy_le_secondLowest H hι) (Complex.normSq_nonneg _)
  · by_cases h₁ : j = j₁
    · subst j
      rw [he₁]
    · rw [vCoeff]
      simp [unitVec, hwSupport j h₀ h₁]

/-- The second restricted eigenvalue is controlled in absolute value by the same quadratic bound. -/
private theorem second_restrict_le_K {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (V : Matrix ι σ ℂ) (hV : Vᴴ * V = 1) (A : Hamiltonian ι) (hσ : 2 ≤ Fintype.card σ) (K : ℝ)
    (hUnit : ∀ v : Vector ι, IsNormalized v → |rayleigh A.mat v| ≤ K) :
    secondLowestEnergy (restrict V A hV) hσ ≤ K := by
  let S := restrict V A hV
  let j : σ := (eigIdx σ).symm ⟨Fintype.card σ - 2, by omega⟩
  let v := eigVec S.mat S.herm j
  have hn : IsNormalized (V *ᵥ v) := by
    change normSq (V *ᵥ v) = 1
    rw [normSq_isometry V hV]
    exact normSq_eigVec S.mat S.herm j
  have he := hUnit (V *ᵥ v) hn
  rw [← rayleigh_isometry V hV A v] at he
  change |rayleigh S.mat v| ≤ K at he
  rw [show rayleigh S.mat v = S.herm.eigenvalues j from rayleigh_eigVec S.mat S.herm j] at he
  have hv : S.herm.eigenvalues j = secondLowestEnergy S hσ := by
    rw [eigenvalues_eq_eigenvalues₀]
    simp [j, secondLowestEnergy, eigvals]
  exact ((le_abs_self _).trans he).trans_eq' hv

/-- Lemma 3.17's second-lowest energy bound, with eigenvalues counted with multiplicity. -/
theorem perturbation_second_lower {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (V : Matrix ι σ ℂ) (hV : Vᴴ * V = 1) (A B : Hamiltonian ι) (J K : ℝ)
    (hJ : 2 * K < J) (hK : 0 ≤ K) (hσ : 2 ≤ Fintype.card σ) (hι : 2 ≤ Fintype.card ι)
    (hvan : ∀ a : Vector σ, B.mat *ᵥ (V *ᵥ a) = 0)
    (hpos : ∀ ψ : Vector ι, IsNormalized ψ → Vᴴ *ᵥ ψ = 0 → J ≤ rayleigh B.mat ψ)
    (hcross : ∀ x y : Vector ι, |((star x) ⬝ᵥ (A.mat *ᵥ y)).re| ≤
      K * Real.sqrt (normSq x) * Real.sqrt (normSq y)) :
    secondLowestEnergy (restrict V A hV) hσ - K ^ 2 / (J - 2 * K) ≤
      secondLowestEnergy (A.add B) hι := by
  let S := restrict V A hV
  let b := secondLowestEnergy S hσ
  have hUnit : ∀ u : Vector ι, IsNormalized u → |rayleigh A.mat u| ≤ K := by
    intro u hu
    have hn : normSq u = 1 := hu
    simpa only [rayleigh, hn, Real.sqrt_one, mul_one] using hcross u u
  have hbK : b ≤ K := second_restrict_le_K V hV A hσ K hUnit
  obtain ⟨ξ, hξ⟩ := exists_groundVec S (by omega)
  obtain ⟨v, hv, hOrth, hTrial⟩ := exists_low_rayleigh_orth (A.add B) hι (V *ᵥ ξ)
  let c := Vᴴ *ᵥ v
  let x := V *ᵥ c
  let y := v - x
  have hvxy : v = x + y := by dsimp only [y]; abel
  have hVy : Vᴴ *ᵥ y = 0 := by
    dsimp only [y, x]
    rw [Matrix.mulVec_sub, isometry_mulVec_mulVec V hV, show Vᴴ *ᵥ v = c from rfl, sub_self]
  have hxy : (star x) ⬝ᵥ y = 0 := by
    dsimp only [x]
    rw [← dotProduct_star_mulVec_left V c y, hVy]
    simp
  have hxc : (star ξ) ⬝ᵥ c = 0 := by
    dsimp only [c]
    rw [dotProduct_star_mulVec_left]
    exact hOrth
  have hns : normSq x + normSq y = 1 := by
    rw [← normSq_add_of_orth hxy, ← hvxy]
    exact hv
  have hAx : normSq x * b ≤ rayleigh A.mat x := by
    dsimp only [x]
    rw [← rayleigh_isometry V hV A c, normSq_isometry V hV c]
    by_cases hc : c = 0
    · simp [hc, rayleigh, normSq, Matrix.mulVec_zero, dotProduct_zero]
    · have hOrthC : (star ξ) ⬝ᵥ unitVec c = 0 := by
        unfold unitVec
        rw [dotProduct_smul, hxc, smul_zero]
      rw [rayleigh_unitVec S.mat hc]
      exact mul_le_mul_of_nonneg_left
        (secondLowest_le_rayleigh_of_orth_ground S hσ ξ (unitVec c) hξ
          (normSq_unitVec hc) hOrthC) (normSq_nonneg_aux c)
  have hAy : -K * normSq y ≤ rayleigh A.mat y := by
    have h := (abs_le.mp (rayleigh_abs_le A.mat hUnit y)).1
    linarith
  have hAxy : -2 * K * Real.sqrt (normSq x) * Real.sqrt (normSq y) ≤
      2 * ((star x) ⬝ᵥ (A.mat *ᵥ y)).re := by
    have h := (abs_le.mp (hcross x y)).1
    linarith
  have hBy : J * normSq y ≤ rayleigh B.mat y := rayleigh_H2_ge B V J hpos hVy
  have hBx : B.mat *ᵥ x = 0 := hvan c
  have hBxx : rayleigh B.mat x = 0 := by simp [rayleigh, hBx]
  have hBxy : ((star x) ⬝ᵥ (B.mat *ᵥ y)).re = 0 := by
    rw [herm_dot_swap B.herm x y, hBx]
    simp
  have hAdec : rayleigh A.mat v =
      rayleigh A.mat x + rayleigh A.mat y + 2 * ((star x) ⬝ᵥ (A.mat *ᵥ y)).re := by
    rw [hvxy]
    exact rayleigh_add_orth A.herm hxy
  have hBdec : rayleigh B.mat v = rayleigh B.mat y := by
    rw [hvxy, rayleigh_add_orth B.herm hxy, hBxx, hBxy]
    ring
  have hTotal : rayleigh (A.add B).mat v = rayleigh A.mat v + rayleigh B.mat v := by
    rw [Hamiltonian.add, rayleigh_add]
  have hcore := core_bound b J K (normSq x) (normSq y) (Real.sqrt (normSq x)) (Real.sqrt (normSq y))
    (Real.sq_sqrt (normSq_nonneg_aux x)) (Real.sq_sqrt (normSq_nonneg_aux y)) hns
    (normSq_nonneg_aux x) (normSq_nonneg_aux y) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hK hbK hJ
  change b - K ^ 2 / (J - 2 * K) ≤ secondLowestEnergy (A.add B) hι
  rw [hTotal, hAdec, hBdec] at hTrial
  linarith [hTrial, hcore, hAx, hAy, hAxy, hBy]

end Qatlib.Papers.AdiabEquiv04.MainResults
