/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.GroundSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The real ground-state transform

Dividing a trial vector by a positive eigenvector converts the
energy above the ground level into a weighted sum of squared
differences. Each negative off-diagonal entry gives a lower bound
on that energy. We keep both directions of each edge in the sum.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Finset Coherent
variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} {x y : ι → ℝ} {E : ℝ}

/-- The signed contribution of an ordered pair of sites, using
the componentwise ratios of a trial vector and a positive vector. -/
def formTerm (A : Matrix ι ι ℝ) (x y : ι → ℝ) (i j : ι) :=
  -(A i j)*x i*x j*(y i/x i-y j/x j)^2

private theorem difference_sum (y z : ι → ℝ) (he : A *ᵥ x = E • x)
    (hy : ∀ i, y i = z i*x i) :
    ∑ i, ∑ j, (y i*(A i j*y j)-(z i)^2*x i*(A i j*x j)) =
      mean y A - E*(∑ i, (y i)^2) := by
  simp only [sum_sub_distrib,← mul_sum]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  change (z i)^2*x i*(A *ᵥ x) i = _
  rw [he,Pi.smul_apply,smul_eq_mul,hy i]
  ring

/-- Exact quadratic form identity for any positive eigenvector of
a real symmetric matrix and any real trial vector. -/
theorem ground_form (ha : A.IsHermitian) (hx : ∀ i, 0 < x i)
    (he : A *ᵥ x = E • x) (y : ι → ℝ) :
    ∑ i, ∑ j, formTerm A x y i j = 2*(mean y A-E*(∑ i, (y i)^2)) := by
  let z := fun i => y i/x i
  have hy (i : ι) : y i = z i*x i := (div_mul_cancel₀ _ (hx i).ne').symm
  let f := fun i j => y i*(A i j*y j)-(z i)^2*x i*(A i j*x j)
  have h (i j : ι) : formTerm A x y i j = f i j+f j i := by
    have hs : A j i = A i j := by simpa using ha.apply i j
    change -(A i j)*x i*x j*(z i-z j)^2 = _
    unfold f
    rw [hs,hy i,hy j]
    ring
  have ht : ∑ i, ∑ j, f i j = mean y A-E*(∑ i, (y i)^2) := difference_sum y z he hy
  have hs : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := sum_comm
  simp only [h,sum_add_distrib,hs,ht,two_mul]

/-- A single ordered edge cannot consume more than twice the
total energy above the positive eigenvector. -/
theorem edge_form (ha : A.IsHermitian) (ho : OffNonpos A)
    (hx : ∀ i, 0 < x i) (he : A *ᵥ x = E • x)
    (hy : ∑ i, (y i)^2 = 1) (i j : ι) :
    formTerm A x y i j ≤ 2*(mean y A-E) := by
  have hp (k l : ι) : 0 ≤ formTerm A x y k l := by
    by_cases h : k=l
    · simp [formTerm,h]
    have ha' := neg_nonneg.mpr (ho k l h)
    have hx' := hx k
    have hx'' := hx l
    unfold formTerm
    positivity
  have h := ground_form ha hx he y
  rw [hy,mul_one] at h
  rw [← h]
  exact (single_le_sum (f := formTerm A x y i) (fun l _ => hp i l) (mem_univ j)).trans
    (single_le_sum (f := fun k => ∑ l, formTerm A x y k l)
      (fun k _ => sum_nonneg fun l _ => hp k l) (mem_univ i))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
