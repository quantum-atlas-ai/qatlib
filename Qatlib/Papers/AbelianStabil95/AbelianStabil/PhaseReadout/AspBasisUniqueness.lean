/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspCanonicalBasis

@[expose] public section

/-!
# Uniqueness of the source canonical lattice basis

[Kitaev1995], Section 1, Equation (1). Two upper-triangular column
families with positive pivots, reduced upper entries and the same
integer span agree entry by entry.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- A member of the additive span of finitely many columns is an
integer linear combination of those very columns. -/
private theorem asp_span_column_coefficients {k : ℕ} (B : Fin k → AspLattice k)
    (v : AspLattice k) (hv : v ∈ AddSubgroup.closure (Set.range B)) :
    ∃ c : Fin k → ℤ, (∑ i : Fin k, c i • B i) = v := by
  let P : AddSubgroup (AspLattice k) :=
    { carrier := {x | ∃ c : Fin k → ℤ, (∑ i : Fin k, c i • B i) = x}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro x y ⟨c,hc⟩ ⟨d,hd⟩
        refine ⟨c+d, ?_⟩
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hc, hd]
      neg_mem' := by
        rintro x ⟨c,hc⟩
        refine ⟨-c, ?_⟩
        simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hc] }
  have h : AddSubgroup.closure (Set.range B) ≤ P := by
    apply (AddSubgroup.closure_le P).2
    rintro _ ⟨j,rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  exact h hv

/-- The value in a row sees only its pivot coefficient if all
coefficients of later columns are zero. -/
private theorem asp_triangular_pivot_row {k : ℕ} (B : Fin k → AspLattice k)
    (hT : ∀ j i, j < i → B j i = 0) (c : Fin k → ℤ) (j : Fin k)
    (hc : ∀ i, j < i → c i = 0) :
    (∑ i : Fin k, c i • B i) j = c j * B j j := by
  simp only [Finset.sum_apply, Pi.smul_apply, Int.zsmul_eq_mul]
  rw [Finset.sum_eq_single j]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h | h
    · rw [hT i j h, mul_zero]
    · rw [hc i h, zero_mul]
  · simp

/-- At the last potentially nonzero row, lattice membership is
divisibility by the corresponding triangular pivot. -/
private theorem asp_triangular_prefix_dvd {k : ℕ} (B : Fin k → AspLattice k)
    (hD : ∀ j, B j j ≠ 0) (hT : ∀ j i, j < i → B j i = 0)
    (v : AspLattice k) (hv : v ∈ AddSubgroup.closure (Set.range B)) (j : Fin k)
    (hz : ∀ i, j < i → v i = 0) : B j j ∣ v j := by
  obtain ⟨c,hc⟩ := asp_span_column_coefficients B v hv
  have hcz (i : Fin k) (hi : j < i) : c i = 0 := by
    by_contra hci
    let S := (Finset.univ : Finset (Fin k)).filter (fun t => c t ≠ 0)
    have hSi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hci⟩
    let t := S.max' ⟨i,hSi⟩
    have ht : t ∈ S := Finset.max'_mem _ _
    have hlt : j < t := hi.trans_le (Finset.le_max' S i hSi)
    have hct (u : Fin k) (hu : t < u) : c u = 0 := by
      by_contra hcu
      have hSu : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcu⟩
      exact (not_le_of_gt hu) (Finset.le_max' S u hSu)
    have he := asp_triangular_pivot_row B hT c t hct
    rw [hc, hz t hlt] at he
    exact (mul_ne_zero (Finset.mem_filter.mp ht).2 (hD t)) he.symm
  have he := asp_triangular_pivot_row B hT c j hcz
  rw [hc, mul_comm] at he
  exact ⟨c j, he⟩

/-- The three entry conditions in the source specify unique
columns for a given full-rank integer lattice. -/
theorem asp_canonical_basis_unique {k : ℕ} (B C : Fin k → AspLattice k)
    (hDB : ∀ j, 0 < B j j) (hDC : ∀ j, 0 < C j j)
    (hTB : ∀ j i, j < i → B j i = 0) (hTC : ∀ j i, j < i → C j i = 0)
    (hUB : ∀ j i, i < j → 0 ≤ B j i ∧ B j i < B i i)
    (hUC : ∀ j i, i < j → 0 ≤ C j i ∧ C j i < C i i)
    (hS : AddSubgroup.closure (Set.range B) = AddSubgroup.closure (Set.range C)) :
    B = C := by
  let S := AddSubgroup.closure (Set.range B)
  have hB (j : Fin k) : B j ∈ S := AddSubgroup.subset_closure ⟨j,rfl⟩
  have hC (j : Fin k) : C j ∈ S := by
    change C j ∈ AddSubgroup.closure (Set.range B)
    rw [hS]
    exact AddSubgroup.subset_closure ⟨j,rfl⟩
  have hdiag (j : Fin k) : B j j = C j j := by
    have hb := asp_triangular_prefix_dvd B (fun i => (hDB i).ne') hTB
      (C j) (hC j) j (fun i hi => hTC j i hi)
    have hBj : B j ∈ AddSubgroup.closure (Set.range C) := hS ▸ hB j
    have hc := asp_triangular_prefix_dvd C (fun i => (hDC i).ne') hTC
      (B j) hBj j (fun i hi => hTB j i hi)
    exact le_antisymm (Int.le_of_dvd (hDC j) hb) (Int.le_of_dvd (hDB j) hc)
  funext j i
  by_contra hne
  let w := B j - C j
  have hw : w ∈ S := S.sub_mem (hB j) (hC j)
  let R := (Finset.univ : Finset (Fin k)).filter (fun t => w t ≠ 0)
  have hwi : w i ≠ 0 := by
    change B j i - C j i ≠ 0
    exact sub_ne_zero.mpr hne
  have hi : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwi⟩
  let t := R.max' ⟨i,hi⟩
  have ht : t ∈ R := Finset.max'_mem _ _
  have hwt : w t ≠ 0 := (Finset.mem_filter.mp ht).2
  have hz (u : Fin k) (hu : t < u) : w u = 0 := by
    by_contra hwu
    exact (not_le_of_gt hu) (Finset.le_max' R u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwu⟩))
  have htj : t < j := by
    by_contra hh
    have hjt : j ≤ t := le_of_not_gt hh
    rcases lt_or_eq_of_le hjt with hlt | he
    · apply hwt
      change B j t - C j t = 0
      rw [hTB j t hlt, hTC j t hlt, sub_self]
    · have hwj : w j = 0 := sub_eq_zero.mpr (hdiag j)
      exact hwt (he ▸ hwj)
  have hd := asp_triangular_prefix_dvd B (fun u => (hDB u).ne') hTB w hw t hz
  have hb := hUB j t htj
  have hc := hUC j t htj
  rw [← hdiag t] at hc
  have hval : w t = B j t - C j t := rfl
  by_cases hp : 0 < w t
  · have hle := Int.le_of_dvd hp hd
    omega
  · have hn : 0 < -w t := by omega
    have hle := Int.le_of_dvd hn (dvd_neg.mpr hd)
    omega

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
