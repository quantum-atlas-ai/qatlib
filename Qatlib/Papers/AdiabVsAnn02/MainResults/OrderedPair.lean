/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.OrderedRigidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-vector minimization for the ordered gap

The sum of the lowest two eigenvalues is the least total energy
of a normalized orthogonal pair. This comparison does not require
choosing eigenvectors continuously along the interpolation.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Finset Coherent
variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ}

private theorem bessel {u x y : ι → ℝ} (hu : ∑ i, (u i)^2 = 1)
    (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1) (ho : x ⬝ᵥ y = 0) :
    (u ⬝ᵥ x)^2+(u ⬝ᵥ y)^2 ≤ 1 := by
  let a := u ⬝ᵥ x
  let b := u ⬝ᵥ y
  have h : 0 ≤ ∑ i, (u i-a*x i-b*y i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have he (i : ι) : (u i-a*x i-b*y i)^2 =
      (u i)^2 + a^2*(x i)^2 + b^2*(y i)^2 - 2*a*(u i*x i) - 2*b*(u i*y i) +
        2*a*b*(x i*y i) := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,hu,hx,hy] at h
  change 0 ≤ 1+a^2*1+b^2*1-2*a*a-2*b*b+2*a*b*(x ⬝ᵥ y) at h
  rw [ho] at h
  change a^2+b^2 ≤ 1
  linarith

variable [DecidableEq ι]

/-- Every normalized orthogonal pair has total energy at least twice
the ground energy plus the ordered gap, including at degeneracies. -/
theorem pair_bound (ha : A.IsHermitian) (hc : 2 ≤ Fintype.card ι)
    {z x y : ι → ℝ} (hz : Ground A z) (hx : ∑ i, (x i)^2 = 1)
    (hy : ∑ i, (y i)^2 = 1) (ho : x ⬝ᵥ y = 0) :
    2*mean z A + lowTwoGapD A ha ≤ mean x A + mean y A := by
  obtain ⟨u,hu,_,hp⟩ := separated ha hc
  linarith only [hz.2 _ hu.1,hp _ hx,hp _ hy,
    mul_le_mul_of_nonneg_left (bessel hu.1 hx hy ho) (lowTwoGapD_nonneg A ha)]

private theorem two_indices (ha : A.IsHermitian) (hc : 2 ≤ Fintype.card ι) :
    ∃ i j, i ≠ j ∧ ha.eigenvalues j = ha.eigenvalues i + lowTwoGapD A ha ∧
      ∀ k, ha.eigenvalues i ≤ ha.eigenvalues k := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) :
    Fin (Fintype.card ι) ≃ ι)
  let a : Fin (Fintype.card ι) := ⟨Fintype.card ι-1,by omega⟩
  let b : Fin (Fintype.card ι) := ⟨Fintype.card ι-2,by omega⟩
  refine ⟨e a,e b,fun h => ?_,?_,?_⟩
  · have hh := congrArg Fin.val (e.injective h)
    dsimp [a,b] at hh
    omega
  · change ha.eigenvalues₀ (e.symm (e b)) =
      ha.eigenvalues₀ (e.symm (e a)) + lowTwoGapD A ha
    rw [e.symm_apply_apply,e.symm_apply_apply,lowTwoGapD,dite_eq_left hc,lowTwoGap,
      add_comm,sub_add_cancel]
  · intro k
    change ha.eigenvalues₀ (e.symm (e a)) ≤ ha.eigenvalues₀ (e.symm k)
    rw [e.symm_apply_apply]
    apply ha.eigenvalues₀_antitone
    change (e.symm k).val ≤ Fintype.card ι-1
    omega

/-- The two eigenvectors witnessing the ordered gap. The first is a
normalized minimum and the second is orthogonal to it. -/
theorem ground_pair (ha : A.IsHermitian) (hc : 2 ≤ Fintype.card ι) :
    ∃ x y : ι → ℝ, Ground A x ∧ (∑ i, (y i)^2) = 1 ∧ x ⬝ᵥ y = 0 ∧
      A *ᵥ x = mean x A • x ∧ A *ᵥ y = (mean x A + lowTwoGapD A ha) • y := by
  obtain ⟨i,j,hij,he,hl⟩ := two_indices ha hc
  let x : ι → ℝ := ⇑(ha.eigenvectorBasis i)
  let y : ι → ℝ := ⇑(ha.eigenvectorBasis j)
  have hx : ∑ k, (x k)^2 = 1 := eigenvector_norm ha i
  have hax : A *ᵥ x = ha.eigenvalues i • x := ha.mulVec_eigenvectorBasis _
  have hay : A *ᵥ y = ha.eigenvalues j • y := ha.mulVec_eigenvectorBasis _
  have hm : mean x A = ha.eigenvalues i := mean_of_eigen hax hx
  refine ⟨x,y,⟨hx,?_⟩,eigenvector_norm ha j,?_,by rw [hm,hax],by rw [hm,← he,hay]⟩
  · intro v hv
    have hu := (coefficients_norm ha v).trans hv
    rw [hm,coefficients_energy ha]
    calc
      _ = ∑ k, (coefficients ha v k)^2 * ha.eigenvalues i := by rw [← sum_mul,hu,one_mul]
      _ ≤ _ := sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hl k) (sq_nonneg _))
  · change (⇑(ha.eigenvectorBasis i)) ⬝ᵥ (⇑(ha.eigenvectorBasis j)) = 0
    rw [← coefficients_apply,coefficients,ha.star_eigenvectorUnitary_mulVec]
    simp [hij]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
