/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspTriangularLattice

@[expose] public section

/-!
# Remainder reduction of the source triangular columns

[Kitaev1995], Section 1, Equation (1). Starting with positive
triangular pivots, process the earlier rows of each column in
decreasing order. The normalized columns generate the same
lattice and the upper entries lie below their corresponding
row pivots.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Reduce the first `m` coordinates from high to low using
integer Euclidean remainders of the given triangular columns. -/
def aspReduceUpper {k : ℕ} (B : Fin k → AspLattice k) : ℕ → AspLattice k → AspLattice k
  | 0, v => v
  | m+1, v => if h : m < k then
      let j : Fin k := ⟨m,h⟩
      aspReduceUpper B m (v - (v j / B j j) • B j)
    else aspReduceUpper B m v

/-- A reduction uses only the designated columns, preserves every
higher coordinate, and bounds each reduced coordinate by its pivot. -/
theorem asp_reduce_upper_spec {k : ℕ} (B : Fin k → AspLattice k)
    (hD : ∀ j, 0 < B j j) (hT : ∀ j i, j < i → B j i = 0)
    (C : AddSubgroup (AspLattice k)) (m : ℕ) (hm : m ≤ k)
    (hC : ∀ i : Fin k, i.val < m → B i ∈ C) (v : AspLattice k) :
    let r := aspReduceUpper B m v
    r - v ∈ C ∧ (∀ i : Fin k, m ≤ i.val → r i = v i) ∧
      (∀ i : Fin k, i.val < m → 0 ≤ r i ∧ r i < B i i) := by
  induction m generalizing v with
  | zero =>
    simp [aspReduceUpper]
  | succ m ih =>
    have hmk : m < k := by omega
    let j : Fin k := ⟨m,hmk⟩
    let w := v - (v j / B j j) • B j
    let r := aspReduceUpper B m w
    change aspReduceUpper B (m+1) v - v ∈ C ∧ _ ∧ _
    simp only [aspReduceUpper, dite_eq_left hmk]
    change r - v ∈ C ∧ (∀ i : Fin k, m+1 ≤ i.val → r i = v i) ∧
      (∀ i : Fin k, i.val < m+1 → 0 ≤ r i ∧ r i < B i i)
    obtain ⟨hmem,hhi,hlo⟩ := ih (by omega) (fun i hi => hC i (by omega)) w
    have hsub : w - v ∈ C := by
      change (v - (v j / B j j) • B j) - v ∈ C
      have he : (v - (v j / B j j) • B j) - v = -((v j / B j j) • B j) := by abel
      rw [he]
      exact C.neg_mem (C.zsmul_mem (hC j (Nat.lt_succ_self m)) _)
    refine ⟨?_, ?_, ?_⟩
    · have he : r-v = (r-w)+(w-v) := by abel
      rw [he]
      exact C.add_mem hmem hsub
    · intro i hi
      have hij : j < i := hi
      change aspReduceUpper B m w i = v i
      rw [hhi i (by omega)]
      change v i - (v j / B j j) * B j i = v i
      rw [hT j i hij, mul_zero, sub_zero]
    · intro i hi
      by_cases hil : i.val < m
      · exact hlo i hil
      · have hij : i = j := Fin.ext (show i.val = m by omega)
        subst i
        change 0 ≤ aspReduceUpper B m w j ∧ aspReduceUpper B m w j < B j j
        rw [hhi j le_rfl]
        have hwj : w j = v j % B j j := by
          change v j - v j / B j j * B j j = _
          have hd := Int.emod_add_ediv_mul (v j) (B j j)
          omega
        rw [hwj]
        exact ⟨Int.emod_nonneg _ (hD j).ne', Int.emod_lt_of_pos _ (hD j)⟩

/-- The normalized matrix has the original triangular pivots, its
entries above each pivot lie in the range prescribed by Equation
(1), and its columns span the same lattice. -/
theorem asp_normalized_triangular_generators {k : ℕ} (B : Fin k → AspLattice k)
    (hD : ∀ j, 0 < B j j) (hT : ∀ j i, j < i → B j i = 0) :
    let A := fun j : Fin k => aspReduceUpper B j.val (B j)
    (∀ j, A j j = B j j) ∧ (∀ j i, j < i → A j i = 0) ∧
      (∀ j i, i < j → 0 ≤ A j i ∧ A j i < A i i) ∧
      AddSubgroup.closure (Set.range A) = AddSubgroup.closure (Set.range B) := by
  let A := fun j : Fin k => aspReduceUpper B j.val (B j)
  let P := AddSubgroup.closure (Set.range A)
  let Q := AddSubgroup.closure (Set.range B)
  have hB (j : Fin k) : B j ∈ Q := AddSubgroup.subset_closure ⟨j,rfl⟩
  have hA (j : Fin k) : A j ∈ P := AddSubgroup.subset_closure ⟨j,rfl⟩
  have hQr (j : Fin k) := asp_reduce_upper_spec B hD hT Q j.val j.isLt.le
    (fun i _ => hB i) (B j)
  have hdiag (j : Fin k) : A j j = B j j := (hQr j).2.1 j le_rfl
  refine ⟨hdiag, ?_, ?_, le_antisymm ?_ ?_⟩
  · intro j i hij
    exact ((hQr j).2.1 i hij.le).trans (hT j i hij)
  · intro j i hij
    change 0 ≤ A j i ∧ A j i < A i i
    rw [hdiag]
    exact (hQr j).2.2 i hij
  · apply (AddSubgroup.closure_le Q).2
    rintro _ ⟨j,rfl⟩
    have he : A j - B j + B j = A j := sub_add_cancel _ _
    change A j ∈ Q
    rw [← he]
    exact Q.add_mem (hQr j).1 (hB j)
  · have hb (m : ℕ) : ∀ j : Fin k, j.val < m → B j ∈ P := by
      induction m with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hj
        by_cases h : j.val < m
        · exact ih j h
        · have he : j.val = m := by omega
          have hr := (asp_reduce_upper_spec B hD hT P j.val j.isLt.le
            (fun i hi => ih i (by simpa only [he] using hi)) (B j)).1
          have heq : A j - (A j - B j) = B j := sub_sub_cancel _ _
          rw [← heq]
          exact P.sub_mem (hA j) hr
    apply (AddSubgroup.closure_le P).2
    rintro _ ⟨j,rfl⟩
    exact hb k j j.isLt

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
