/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LatticeSupport

@[expose] public section

/-!
# Finite lattice sum for the local QITE error

Summing over lattice sites avoids a continuum approximation to a
discrete tail. Every displacement has a sign and a magnitude in
each coordinate. Allowing both signs at zero only increases the sum.
The bound is uniform in the volume, the boundary, and the placement
of the sites in the integer lattice.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LatticeKernel

open Qatlib.Papers.QImagTime19.MainResults.LatticeSupport

variable {d N : ℕ} {C : ℝ}

/-- Exponential weight for a pair of sites at Manhattan distance r. -/
def kernel (C : ℝ) (r : ℕ) : ℝ := Real.exp (-(r : ℝ) / (4 * C))

/-- A uniform majorant for the sum of pair weights at one readout site. -/
def mass (C : ℝ) (d : ℕ) : ℝ := (2 / (1 - Real.exp (-1 / (4 * C)))) ^ d

theorem mass_pos (d : ℕ) (hC : 0 < C) : 0 < mass C d := by
  have : 0 < 1 - Real.exp (-1 / (4 * C)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity)))
  unfold mass
  positivity

private theorem geometric (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) :
    (∑ x : Bool × Fin n, r ^ x.2.val) ≤ 2 / (1 - r) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← two_mul,
    Fin.sum_univ_eq_sum_range (fun i => r ^ i)]
  apply (le_div_iff₀ (sub_pos.mpr hl)).mpr
  rw [mul_assoc, geom_sum_mul_neg]
  linarith [pow_nonneg hr n]

private theorem product_bound (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) :
    (∑ x : Fin d → Bool × Fin n, ∏ t, r ^ (x t).2.val) ≤ (2 / (1-r)) ^ d := by
  rw [← Fintype.prod_sum (fun (_ : Fin d) (x : Bool × Fin n) => r ^ x.2.val)]
  simpa using pow_le_pow_left₀ (by positivity) (geometric n hr hl) d

/-- The sum over all terms at one site is bounded by a product of
finite geometric sums, independent of the total number of sites. -/
theorem lattice (p : Fin N ↪ (Fin d → ℤ)) (j : Fin N) (hC : 0 < C) :
    (∑ i : Fin N, kernel C (manhattan (p j) (p i))) ≤ mass C d := by
  let r := Real.exp (-1 / (4 * C))
  let D (i : Fin N) (t : Fin d) := p j t - p i t
  let M := Finset.univ.sup (fun i => Finset.univ.sup fun t => (D i t).natAbs) + 1
  have hm (i : Fin N) (t : Fin d) : (D i t).natAbs < M := by
    apply Nat.lt_succ_of_le
    exact (Finset.le_sup (f := fun u => (D i u).natAbs) (Finset.mem_univ t)).trans
      (Finset.le_sup (f := fun k => Finset.univ.sup fun u => (D k u).natAbs)
        (Finset.mem_univ i))
  let enc (i : Fin N) (t : Fin d) : Bool × Fin M :=
    (decide (D i t < 0), ⟨(D i t).natAbs,hm i t⟩)
  have hi : Function.Injective enc := by
    intro a b h
    apply p.injective
    funext t
    have hs : (D a t < 0 ↔ D b t < 0) := by
      simpa [enc] using congrArg Prod.fst (congrFun h t)
    have ha : (D a t).natAbs = (D b t).natAbs :=
      congrArg (fun x => x.2.val) (congrFun h t)
    unfold D at hs ha
    omega
  let g (x : Fin d → Bool × Fin M) := ∏ t, r ^ (x t).2.val
  have he (i : Fin N) : kernel C (manhattan (p j) (p i)) = g (enc i) := by
    unfold g
    rw [Finset.prod_pow_eq_pow_sum]
    unfold kernel r
    rw [← Real.exp_nat_mul]
    congr 1
    change -((manhattan (p j) (p i) : ℕ) : ℝ) / (4 * C) =
      (manhattan (p j) (p i) : ℝ) * (-1 / (4 * C))
    ring
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hl : r < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  calc
    _ = ∑ x ∈ Finset.univ.image enc, g x := by rw [Finset.sum_image hi.injOn]; simp_rw [he]
    _ ≤ ∑ x, g x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg hr _)
    _ ≤ _ := product_bound M hr hl

end Qatlib.Papers.QImagTime19.MainResults.LatticeKernel
