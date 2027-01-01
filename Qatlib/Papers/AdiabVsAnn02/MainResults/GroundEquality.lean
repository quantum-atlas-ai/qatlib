/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.OrderedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Equality in the real ground energy bound

Allowing an arbitrary squared norm lets us compare an eigenvector
with its componentwise absolute value. A second criterion detects
simplicity when every ground eigenvector is determined by one entry.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Finset Coherent
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {z : ι → ℝ}

private theorem least_energy (ha : A.IsHermitian) (hz : Ground A z) (j : ι) :
    mean z A ≤ ha.eigenvalues j :=
  (hz.2 _ (eigenvector_norm ha j)).trans_eq
    (mean_of_eigen (ha.mulVec_eigenvectorBasis j) (eigenvector_norm ha j))

/-- Variational bound on the entire real vector space, without
a separate nonzero hypothesis. -/
theorem ground_lower (ha : A.IsHermitian) (hz : Ground A z) (x : ι → ℝ) :
    mean z A * (∑ i, (x i)^2) ≤ mean x A := by
  rw [coefficients_energy ha x,← coefficients_norm ha x,mul_comm, sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (least_energy ha hz j) (sq_nonneg _)

/-- A vector attaining the ground energy per unit squared norm
satisfies the actual eigenvalue equation, also in a degenerate space. -/
theorem ground_eigen (ha : A.IsHermitian) (hz : Ground A z) {x : ι → ℝ}
    (hx : mean x A ≤ mean z A * ∑ i, (x i)^2) :
    A *ᵥ x = mean z A • x := by
  have hh := le_antisymm hx (ground_lower ha hz x)
  rw [coefficients_energy ha x,← coefficients_norm ha x] at hh
  let c := coefficients ha x
  let E := mean z A
  have hs : ∑ j, (c j)^2*(ha.eigenvalues j-E) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    exact sub_eq_zero.mpr (hh.trans (mul_comm _ _))
  have hp (j : ι) : c j * (ha.eigenvalues j-E) = 0 := by
    have he := (sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (least_energy ha hz j)))).mp hs
    rcases mul_eq_zero.mp (he j (mem_univ j)) with h|h
    · exact mul_eq_zero_of_left (sq_eq_zero_iff.mp h) _
    · exact mul_eq_zero_of_right _ h
  have hc : diagonal ha.eigenvalues *ᵥ c = E • c := by
    funext j
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
    linarith only [hp j]
  let U := (ha.eigenvectorUnitary : Matrix ι ι ℝ)
  have he : A = U * diagonal ha.eigenvalues * star U := by
    simpa only [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp]
      using ha.spectral_theorem
  calc
    _ = (U * diagonal ha.eigenvalues * star U) *ᵥ x := by rw [← he]
    _ = U *ᵥ (diagonal ha.eigenvalues *ᵥ c) := by rw [← mulVec_mulVec,← mulVec_mulVec]; rfl
    _ = _ := by
      rw [hc,mulVec_smul]
      change E • (U *ᵥ (star U *ᵥ x)) = E • x
      rw [mulVec_mulVec,show U * star U = 1 from ha.eigenvectorUnitary.property.2,one_mulVec]

/-- If a ground eigenvector vanishing at a distinguished index must
be zero, the ordered gap is strictly positive. -/
theorem gap_of_index (ha : A.IsHermitian) (hc : 2 ≤ Fintype.card ι) (j : ι)
    (hi : ∀ u : ι → ℝ, Ground A u → ∀ x : ι → ℝ,
      A *ᵥ x = mean u A • x → x j = 0 → x = 0) : 0 < lowTwoGapD A ha := by
  refine (lowTwoGapD_nonneg _ _).lt_of_ne ?_
  intro hg
  obtain ⟨u,v,hu,hv,ho,he,hf⟩ := ground_pair ha hc
  rw [← hg,add_zero] at hf
  have hw : A *ᵥ (u j • v-v j • u) = mean u A • (u j • v-v j • u) := by
    rw [mulVec_sub,mulVec_smul,mulVec_smul,he,hf,smul_sub,
      smul_comm (u j),smul_comm (v j)]
  have h := hi u hu _ hw (by simp [mul_comm])
  have hz := congrArg (fun w : ι → ℝ => w ⬝ᵥ v) h
  have hvv : v ⬝ᵥ v = 1 := by simpa only [dotProduct,← sq] using hv
  simp only [sub_dotProduct,smul_dotProduct,ho,hvv,smul_eq_mul,mul_one,
    mul_zero,sub_zero,zero_dotProduct] at hz
  have hu' := hu.1
  rw [hi _ hu _ he hz] at hu'
  simp at hu'

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
