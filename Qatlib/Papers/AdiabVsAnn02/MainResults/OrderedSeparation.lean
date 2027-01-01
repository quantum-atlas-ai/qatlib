/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.OrderedRayleigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separation by the actual two lowest eigenvalues

A normalized trial vector pays at least the ordered gap times
its squared distance from the line of the last basis vector.
The inequality also applies to a multiple lowest eigenvalue.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Finset Coherent
variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ}

/-- A normalized minimizer of the real quadratic form. -/
def Ground (A : Matrix ι ι ℝ) (v : ι → ℝ) : Prop :=
  (∑ i, (v i)^2) = 1 ∧ ∀ x : ι → ℝ, (∑ i, (x i)^2) = 1 → mean v A ≤ mean x A

/-- The norm deficit after projection off a unit vector. -/
theorem deficit {u x : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) (hx : ∑ i, (x i)^2 = 1) :
    ∑ i, (x i-(u ⬝ᵥ x)*u i)^2 = 1-(u ⬝ᵥ x)^2 := by
  let a := u ⬝ᵥ x
  have he (i : ι) : (x i-a*u i)^2 = (x i)^2 - 2*a*(u i*x i) + a^2*(u i)^2 := by ring
  change ∑ i, (x i-a*u i)^2 = 1-a^2
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,hu,hx]
  change 1-2*a*a+a^2*1 = _
  ring

variable [DecidableEq ι]

private theorem last_vector (ha : A.IsHermitian) (hc : 2 ≤ Fintype.card ι) :
    ∃ j : ι, ∀ i, i ≠ j → ha.eigenvalues j + lowTwoGapD A ha ≤ ha.eigenvalues i := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) :
    Fin (Fintype.card ι) ≃ ι)
  let k : Fin (Fintype.card ι) := ⟨Fintype.card ι-1,by omega⟩
  refine ⟨e k,fun i hi => ?_⟩
  have hne : e.symm i ≠ k := fun h => hi (e.symm_apply_eq.mp h)
  have hz : (e.symm i).val ≠ Fintype.card ι-1 := fun h => hne (Fin.ext h)
  change ha.eigenvalues₀ (e.symm (e k)) + lowTwoGapD A ha ≤ ha.eigenvalues₀ (e.symm i)
  rw [e.symm_apply_apply,lowTwoGapD,dite_eq_left hc,lowTwoGap,add_comm,sub_add_cancel]
  apply ha.eigenvalues₀_antitone
  change (e.symm i).val ≤ Fintype.card ι-2
  omega

private theorem spectral_penalty (ha : A.IsHermitian) (j : ι)
    (hj : ∀ i, i ≠ j → ha.eigenvalues j + lowTwoGapD A ha ≤ ha.eigenvalues i)
    (x : ι → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    ha.eigenvalues j + lowTwoGapD A ha * (1 - (coefficients ha x j)^2) ≤ mean x A := by
  let g := lowTwoGapD A ha
  let u := coefficients ha x
  have hu : ∑ i, (u i)^2 = 1 := (coefficients_norm ha x).trans hx
  have hs (i : ι) : (u i)^2 * (ha.eigenvalues j+g) -
      (if i=j then (u j)^2*g else 0) ≤ (u i)^2 * ha.eigenvalues i := by
    by_cases hi : i=j
    · rw [hi,ite_eq_left rfl]
      exact le_of_eq (by ring)
    · rw [ite_eq_right hi,sub_zero]
      exact mul_le_mul_of_nonneg_left (hj i hi) (sq_nonneg _)
  have h := sum_le_sum (s := univ) (fun i _ => hs i)
  rw [sum_sub_distrib,← sum_mul,hu,sum_ite_eq' _ j _,ite_eq_left (mem_univ _)] at h
  rw [coefficients_energy]
  change ha.eigenvalues j + g * (1-(u j)^2) ≤ ∑ i, (u i)^2 * ha.eigenvalues i
  linarith only [h]

/-- The chosen normalized minimum is an eigenvector and certifies
the gap on every normalized competitor, without a simplicity hypothesis. -/
theorem separated (ha : A.IsHermitian) (hc : 2 ≤ Fintype.card ι) :
    ∃ u : ι → ℝ, Ground A u ∧ A *ᵥ u = mean u A • u ∧
      ∀ x : ι → ℝ, (∑ i, (x i)^2) = 1 →
        mean u A + lowTwoGapD A ha * (1-(u ⬝ᵥ x)^2) ≤ mean x A := by
  obtain ⟨j,hj⟩ := last_vector ha hc
  let u : ι → ℝ := ⇑(ha.eigenvectorBasis j)
  have hu : ∑ i, (u i)^2 = 1 := eigenvector_norm ha j
  have he : A *ᵥ u = ha.eigenvalues j • u := ha.mulVec_eigenvectorBasis j
  have hm : mean u A = ha.eigenvalues j := mean_of_eigen he hu
  have hp (x : ι → ℝ) (hx : ∑ i, (x i)^2 = 1) :
      mean u A + lowTwoGapD A ha * (1-(u ⬝ᵥ x)^2) ≤ mean x A := by
    rw [hm]
    simpa only [coefficients_apply] using spectral_penalty ha j hj x hx
  refine ⟨u,⟨hu,fun x hx => ?_⟩,by rw [hm,he],hp⟩
  have hz : 0 ≤ 1-(u ⬝ᵥ x)^2 := by
    rw [← deficit hu hx]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  exact (le_add_of_nonneg_right (mul_nonneg (lowTwoGapD_nonneg _ _) hz)).trans (hp x hx)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
