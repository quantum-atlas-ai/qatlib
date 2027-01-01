/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Setup

@[expose] public section

/-!
# A reflection with small expectation on a prescribed marginal

Choose signs for the Schmidt weights so that the signed sum is no
larger in magnitude than the largest weight. The resulting observable
both preserves the marginal and has eigenvalues in {−1,1}. This is
used with the all-domain correlation bound in arXiv:1901.07653v3,
Equation (24).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport.BalancedSign

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder


variable {I : Type*}

/-- Add each new weight with the sign opposing the accumulated sum. -/
theorem balance (w : I → ℝ) (a : ℝ) (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i)
    (hle : ∀ i, w i ≤ a) (S : Finset I) :
    ∃ f : I → ℝ, (∀ i, f i * f i = 1) ∧ |∑ i ∈ S, f i * w i| ≤ a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp, by simpa using ha⟩
  | @insert x T hx ih =>
    obtain ⟨f,hf,hb⟩ := ih
    let b := ∑ i ∈ T, f i * w i
    let c : ℝ := if 0 ≤ b then -1 else 1
    let g := Function.update f x c
    refine ⟨g,?_,?_⟩
    · intro i
      by_cases hi : i = x
      · subst i
        simp only [g,Function.update_self]
        unfold c
        split <;> norm_num
      · simpa only [g,Function.update_of_ne hi] using hf i
    have hg : ∑ i ∈ T, g i * w i = b := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [show g i = f i from Function.update_of_ne (by rintro rfl; contradiction) _ _]
    rw [Finset.sum_insert hx,hg,show g x = c from Function.update_self _ _ _,abs_le]
    obtain ⟨h₀,h₁⟩ := abs_le.mp (show |b| ≤ a from hb)
    unfold c
    split <;> constructor <;> linarith [hw x,hle x]

variable [Fintype I] [DecidableEq I]

private theorem trace_map (U : Matrix.unitaryGroup I ℂ) (X : Matrix I I ℂ) :
    (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U X).trace = X.trace := by
  change (U.val * X * star U.val).trace = _
  rw [Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp U.property, Matrix.one_mul]

/-- The signed spectral reflection is Hermitian and unitary, fixes the
marginal by conjugation, and has expectation bounded by a single
eigenvalue of the marginal. -/
theorem reflection [Nonempty I] {ρ : Matrix I I ℂ} (h : ρ.PosSemidef) :
    ∃ (A : Matrix I I ℂ) (i : I), A.IsHermitian ∧ A ∈ Matrix.unitaryGroup I ℂ ∧
      A * ρ * Aᴴ = ρ ∧ ‖(A * ρ).trace‖ ≤ h.isHermitian.eigenvalues i := by
  let w := h.isHermitian.eigenvalues
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  obtain ⟨f,hf,hb⟩ := balance w (w i) (h.eigenvalues_nonneg i)
    h.eigenvalues_nonneg (fun j => hi j (Finset.mem_univ _)) Finset.univ
  let D := diagonal fun j => (f j : ℂ)
  let M := diagonal fun j => (w j : ℂ)
  let U := h.isHermitian.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U
  have he : ρ = F M := h.isHermitian.spectral_theorem
  have hs : star D = D := by
    unfold D
    rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
    simp
  have h₂ : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext j
    simp [← Complex.ofReal_mul,hf]
  have hm : D * M = M * D := by
    simp only [D,M,Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)
  have hs' : (F D)ᴴ = F D := by rw [← Matrix.star_eq_conjTranspose,← map_star,hs]
  have hp : F D * F D = 1 := by rw [← map_mul,h₂,map_one]
  refine ⟨F D,i,hs',Matrix.mem_unitaryGroup_iff.mpr ?_,?_,?_⟩
  · rw [Matrix.star_eq_conjTranspose,hs',hp]
  · rw [hs',he,← map_mul,hm,map_mul,Matrix.mul_assoc,hp,Matrix.mul_one]
  · have ht : (D*M).trace = ((∑ j, f j * w j : ℝ) : ℂ) := by
      simp [D,M,Matrix.diagonal_mul_diagonal,Matrix.trace,Complex.ofReal_sum]
    conv_lhs => rw [he,← map_mul,trace_map,ht,Complex.norm_real,Real.norm_eq_abs]
    exact hb

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport.BalancedSign
