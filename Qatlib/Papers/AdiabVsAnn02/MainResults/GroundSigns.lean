/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.GroundEquality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ground-state zeros and negative matrix entries

For a real matrix with nonpositive off-diagonal entries, taking
absolute values cannot increase energy. The ground equation for
this new vector propagates a zero along every negative coupling.
A diagonal path endpoint uses a separate uniqueness argument.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Finset Matrix Coherent
variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} {z x : ι → ℝ}

/-- The sign condition on entries away from the diagonal. -/
def OffNonpos (A : Matrix ι ι ℝ) : Prop := ∀ i j, i ≠ j → A i j ≤ 0

/-- Taking componentwise absolute values of a real vector never
increases the energy under the off-diagonal sign condition. -/
theorem abs_mean (hn : OffNonpos A) (x : ι → ℝ) :
    mean (fun i => |x i|) A ≤ mean x A := by
  simp only [mean,mulVec,dotProduct,mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases h : i = j
  · rw [h]
    linarith only [congrArg (fun a => A j j * a) (sq_abs (x j))]
  · have ht := le_abs_self (x i*x j)
    rw [abs_mul] at ht
    linarith only [mul_le_mul_of_nonpos_left ht (hn i j h)]

variable [DecidableEq ι]

/-- The absolute value of a ground eigenvector is a ground eigenvector,
with no restriction on the normalization or multiplicity. -/
theorem abs_eigen (ha : A.IsHermitian) (hn : OffNonpos A) (hz : Ground A z)
    (he : A *ᵥ x = mean z A • x) :
    A *ᵥ (fun i => |x i|) = mean z A • (fun i => |x i|) := by
  apply ground_eigen ha hz
  refine (abs_mean hn x).trans_eq ?_
  change x ⬝ᵥ (A *ᵥ x) = _
  rw [he,dotProduct_smul]
  simp only [dotProduct,← sq,sq_abs,smul_eq_mul]

/-- A ground eigenvector that vanishes at one end of a negative
edge must vanish at the other end. -/
theorem propagate (ha : A.IsHermitian) (hn : OffNonpos A) (hz : Ground A z)
    (he : A *ᵥ x = mean z A • x) {i j : ι} (h : x i = 0) (hij : A i j < 0) :
    x j = 0 := by
  have hs : ∑ k, A i k * |x k| = 0 := by
    have h₁ := congrFun (abs_eigen ha hn hz he) i
    simpa only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,h,abs_zero,mul_zero] using h₁
  have hp (k : ι) (_ : k ∈ univ) : A i k * |x k| ≤ 0 := by
    by_cases hk : i=k
    · rw [← hk,h,abs_zero,mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (hn i k hk) (abs_nonneg _)
  have hj := (sum_eq_zero_iff_of_nonpos hp).mp hs j (mem_univ j)
  exact abs_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left hij.ne)

/-- At a diagonal endpoint a unique minimal cost forces a positive
ordered gap. -/
theorem diagonal_positive (ha : A.IsHermitian) (hc : 2 ≤ Fintype.card ι)
    (f : ι → ℝ) (hA : A = diagonal f) (j : ι) (hj : ∀ i, i ≠ j → f j < f i) :
    0 < lowTwoGapD A ha := by
  subst A
  apply gap_of_index ha hc j
  intro z hz x he hx
  have hm : mean z (diagonal f) ≤ f j := by
    have hunit : ∑ i, ((Pi.single j 1 : ι → ℝ) i)^2 = 1 := by simp [Pi.single_apply]
    simpa [mean_diag,Pi.single_apply] using hz.2 _ hunit
  funext i
  change x i = 0
  by_cases h : i=j
  · rwa [h]
  have hi := congrFun he i
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at hi
  by_contra hne
  exact (hm.trans_lt (hj i h)).ne' (mul_right_cancel₀ hne hi)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
