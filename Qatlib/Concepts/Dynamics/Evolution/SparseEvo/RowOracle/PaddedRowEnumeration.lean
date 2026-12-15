/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Ordered sparse rows with zero padding

The nonzero support of each row of a finite complex matrix is enumerated in a fixed,
arbitrary order. A query beyond the row degree returns the row label and zero, as in
[ChildsKothari2011], Section 3 ([preprint](https://arxiv.org/abs/1003.3683v2)).
The row label in a padded record can also occur in a genuine diagonal record. The weight
distinguishes these cases. Hermiticity identifies the reverse edge and its conjugate weight.
The inverse of the support equivalence is used in proofs and carries no oracle cost claim.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Concepts.SparseEvo.RowOracle

open scoped BigOperators Matrix

variable {ι : Type*}

/-- The columns with nonzero entries in a given row. -/
abbrev RowSupport (H : Matrix ι ι ℂ) (i : ι) := {j : ι // H i j ≠ 0}

/-- A uniform bound on the number of nonzero entries in each finite row. -/
def RowSparse [Finite ι] (H : Matrix ι ι ℂ) (d : ℕ) : Prop :=
  ∀ i, Nat.card (RowSupport H i) ≤ d

/-- A choice of ordering for each nonzero row support, with a common slot budget. -/
structure RowOrdering (H : Matrix ι ι ℂ) (d : ℕ) where
  /-- The number of nonzero entries in each row. -/
  degree : ι → ℕ
  /-- Each row's degree fits the common slot budget. -/
  degree_le : ∀ i, degree i ≤ d
  /-- The slots below the degree enumerate exactly the nonzero columns. -/
  order : ∀ i, Fin (degree i) ≃ RowSupport H i

variable {H : Matrix ι ι ℂ} {d : ℕ}

/-- Every finite row-sparse matrix admits an ordering, and every ordering bounds its sparsity. -/
theorem row_sparse_iff_nonempty_row_ordering [Finite ι] :
    RowSparse H d ↔ Nonempty (RowOrdering H d) := by
  constructor
  · intro h
    exact ⟨⟨fun i => Nat.card (RowSupport H i), h,
      fun i => (Finite.equivFin (RowSupport H i)).symm⟩⟩
  · rintro ⟨r⟩ i
    simpa only [← Nat.card_congr (r.order i), Nat.card_fin] using r.degree_le i

namespace RowOrdering

variable (r : RowOrdering H d)

/-- The exact query record at a zero-based slot, padded by the row label and zero. -/
def query (i : ι) (k : Fin d) : ι × ℂ :=
  if h : k.val < r.degree i then
    let j := (r.order i ⟨k.val, h⟩).val
    (j, H i j)
  else (i, 0)

/-- The column component of the exact row query. -/
def neighbor (i : ι) (k : Fin d) : ι := (r.query i k).1

/-- The complex weight component of the exact row query. -/
def weight (i : ι) (k : Fin d) : ℂ := (r.query i k).2

/-- An active slot returns its enumerated column and the corresponding matrix entry. -/
theorem query_of_lt (i : ι) (k : Fin d) (h : k.val < r.degree i) :
    r.query i k = ((r.order i ⟨k.val, h⟩).val, H i (r.order i ⟨k.val, h⟩).val) := by
  simp [query, h]

/-- A slot at or above the degree returns the row label and zero. -/
theorem query_of_degree_le (i : ι) (k : Fin d) (h : r.degree i ≤ k.val) :
    r.query i k = (i, 0) := by
  simp [query, not_lt_of_ge h]

/-- Nonzero weight detects active slots, even when the neighbor equals the row label. -/
theorem weight_ne_zero_iff (i : ι) (k : Fin d) :
    r.weight i k ≠ 0 ↔ k.val < r.degree i := by
  by_cases h : k.val < r.degree i
  · simpa [weight, r.query_of_lt i k h, h] using (r.order i ⟨k.val, h⟩).property
  · simp [weight, r.query_of_degree_le i k (Nat.le_of_not_gt h), h]

/-- Each nonzero entry has a unique active slot with precisely its column and weight. -/
theorem exists_unique_query (i j : ι) (h : H i j ≠ 0) :
    ∃! k : Fin d, r.query i k = (j, H i j) := by
  let s := (r.order i).symm ⟨j, h⟩
  let k : Fin d := ⟨s.val, s.isLt.trans_le (r.degree_le i)⟩
  have hk : r.query i k = (j, H i j) := by
    rw [r.query_of_lt i k s.isLt]
    change ((r.order i s).val, H i (r.order i s).val) = _
    simp [s]
  refine ⟨k, hk, ?_⟩
  intro l hl
  have ha : l.val < r.degree i := (r.weight_ne_zero_iff i l).mp (by simpa [weight, hl] using h)
  have he : r.order i ⟨l.val, ha⟩ = r.order i s := by
    apply Subtype.ext
    simpa [query, ha, s] using congrArg Prod.fst hl
  have hs := (r.order i).injective he
  exact Fin.ext (congrArg (fun t : Fin (r.degree i) => t.val) hs)

/-- In a Hermitian matrix an active slot has exactly one reverse slot, whose weight
is the complex conjugate of the forward weight. -/
theorem exists_unique_reverse_query (hH : H.IsHermitian) (i : ι) (k : Fin d)
    (hk : k.val < r.degree i) :
    ∃! l : Fin d, r.query (r.neighbor i k) l = (i, star (r.weight i k)) := by
  let j := r.neighbor i k
  have hw : r.weight i k = H i j := by simp [weight, neighbor, j, r.query_of_lt i k hk]
  have hj : H j i = star (r.weight i k) := by rw [hw, hH.apply j i]
  have hz : H j i ≠ 0 := by
    rw [hj, star_ne_zero]
    exact (r.weight_ne_zero_iff i k).mpr hk
  rw [← hj]
  exact r.exists_unique_query j i hz

/-- The padded records sum to the original row for every summand vanishing at a zero weight. -/
theorem sum_query [Fintype ι] {A : Type*} [AddCommMonoid A] (i : ι)
    (f : ι → ℂ → A) (hzero : ∀ j, f j 0 = 0) :
    ∑ k : Fin d, f (r.neighbor i k) (r.weight i k) = ∑ j, f j (H i j) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun k : Fin d => k.val < r.degree i),
    ← Finset.sum_filter_add_sum_filter_not (p := fun j => H i j ≠ 0)]
  have hpad : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k.val < r.degree i),
      f (r.neighbor i k) (r.weight i k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_filter] at hk
    simp [weight, r.query_of_degree_le i k (Nat.le_of_not_gt hk.2), hzero]
  have hzeros : ∑ j ∈ Finset.univ.filter (fun j => ¬ H i j ≠ 0), f j (H i j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_filter] at hj
    simp [not_not.mp hj.2, hzero]
  rw [hpad, hzeros, add_zero, add_zero]
  refine Finset.sum_bij (fun k hk => (r.order i ⟨k.val, (Finset.mem_filter.mp hk).2⟩).val)
    ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (r.order i ⟨k.val,
      (Finset.mem_filter.mp hk).2⟩).property⟩
  · intro k hk l hl he
    have hs := (r.order i).injective (Subtype.ext he)
    exact Fin.ext (congrArg (fun t : Fin (r.degree i) => t.val) hs)
  · intro j hj
    let s := (r.order i).symm ⟨j, (Finset.mem_filter.mp hj).2⟩
    refine ⟨⟨s.val, s.isLt.trans_le (r.degree_le i)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, ?_⟩
    change (r.order i s).val = j
    simp [s]
  · intro k hk
    simp [neighbor, weight, r.query_of_lt i k (Finset.mem_filter.mp hk).2]

/-- Matrix-vector multiplication is a sum of the queried weights times the neighbor amplitudes. -/
theorem mul_vec_eq_sum_query [Fintype ι] (i : ι) (v : ι → ℂ) :
    (H *ᵥ v) i = ∑ k : Fin d, r.weight i k * v (r.neighbor i k) :=
  (r.sum_query i (fun j w => w * v j) (fun j => zero_mul (v j))).symm

/-- Padding and arbitrary enumeration preserve the Euclidean norm of each row. -/
theorem weight_euclidean_norm [Fintype ι] (i : ι) :
    ‖(WithLp.toLp 2 (r.weight i) : EuclideanSpace ℂ (Fin d))‖ =
      ‖(WithLp.toLp 2 (H i) : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (r.sum_query i (fun _ w => ‖w‖ ^ 2) (by simp))

end RowOrdering
end Qatlib.Concepts.SparseEvo.RowOracle
