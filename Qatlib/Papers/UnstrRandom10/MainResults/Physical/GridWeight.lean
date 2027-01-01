/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Mesh
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Overlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common witness for all words crossing in a given cell

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}
namespace Crossing

variable {x y z : Bits n} {g d r : ℝ}


/-- Only the original potential, the filled level and the clock enter
the comparison vector. It is shared by all words in this cell. -/
def common (π : Equiv.Perm (Bits n)) (m : ℕ) (s : ℝ) :=
  ground (field_hermitian (filled π m) s)

/-- A large instantaneous gap at a crossing forces positive weight in
the shared normalized vector at the selected output. -/
theorem pays (hn : 0 < n) (hg : 0 < g) (hs : s ∈ Icc (0:ℝ) 1)
    (ha : g/2 ≤ offset π x s) (hb : offset π x s ≤ 3*g/4)
    (he : g < minGap (toggle x π)) :
    g^2/16 ≤ (n:ℝ)^2 * (common π (band x) s (π x))^2 := by
  have hN : s * band x ≤ (n:ℝ) := by
    have hu : (band x:ℝ) ≤ n := Nat.cast_le.mpr (band_range hn x).2
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hs.2).trans hu
  have hr : 0 ≤ s * band x := mul_nonneg hs.1 (Nat.cast_nonneg _)
  have hh := he.le.trans (minGap_le _ hs)
  exact site_cost (field_hermitian (cost (toggle x π)) s)
    (field_hermitian (filled π (band x)) s) (π x) hg hr hN hh ha hb
    (fun u v => rank_one π x u v s)

/-- Weight assigned by one grid cell to a word. -/
def weightAt (π : Equiv.Perm (Bits n)) (g : ℝ) (m j : ℕ) (x : Bits n) :=
  (n:ℝ)^2 * (common π m ((j:ℝ)/cuts n g) (π x))^2

/-- Each grid cell has a fixed total budget, even when its ground space is degenerate. -/
theorem weight_total_at (π : Equiv.Perm (Bits n)) (g : ℝ) (m j : ℕ) :
    (∑ x, weightAt π g m j x) = (n:ℝ)^2 := by
  let b := common π m ((j:ℝ)/cuts n g)
  have h : (∑ x, b (π x)^2) = 1 := by
    rw [Equiv.sum_comp π (fun i => b i ^ 2)]
    simp only [sq]
    exact ground_unit _
  unfold weightAt
  rw [← Finset.mul_sum,h,mul_one]

/-- Each word with a large minimum gap uses at least this amount at
some grid point and some filled level. -/
theorem charged (hn : 0 < n) (hg : 0 < g) (h1 : g ≤ 1)
    (π : Equiv.Perm (Bits n)) (x : Bits n) :
    flag (g < minGap (toggle x π)) * (g^2/16) ≤
    ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (cuts n g), weightAt π g m j x := by
  have hh (m j : ℕ) : 0 ≤ weightAt π g m j x := by unfold weightAt; positivity
  have allm (m : ℕ) : 0 ≤ ∑ j ∈ Finset.Icc 1 (cuts n g), weightAt π g m j x :=
    Finset.sum_nonneg fun j _ => hh _ _
  by_cases he : g < minGap (toggle x π)
  · obtain ⟨j,hj,hs,ha,hb⟩ := crossing hn hg h1 π x
    rw [yes he,one_mul]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => allm i)
      (Finset.mem_Icc.mpr (band_range hn x)))
    · refine le_trans ?_ (Finset.single_le_sum (fun i _ => hh (band x) i) hj)
      exact pays hn hg hs ha hb he
  rw [no he,zero_mul]
  exact Finset.sum_nonneg fun i _ => allm i

end Crossing

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
