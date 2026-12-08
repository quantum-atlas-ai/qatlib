/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspSourceOrbit
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

/-!
# Bounded triangular columns for modular stabilizer lattices

[Kitaev1995], Section 1, Equation (1). A subgroup of the integer
coordinate lattice containing all vectors divisible by a positive
integer has triangular generators. A pivot divides the modulus,
and its column can be chosen in the finite residue range above
the pivot. This algebraic statement does not count an elimination
algorithm.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Vectors in the input lattice supported up to the given coordinate. -/
private def aspLatticePrefix {k : ℕ} (S : AddSubgroup (AspLattice k)) (j : Fin k) :
    AddSubgroup (AspLattice k) where
  carrier := {v | v ∈ S ∧ ∀ i, j < i → v i = 0}
  zero_mem' := ⟨S.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨S.add_mem hx hy, fun i hij => ?_⟩
    simp [hx' i hij, hy' i hij]
  neg_mem' := by
    rintro x ⟨hx,hx'⟩
    refine ⟨S.neg_mem hx, fun i hij => ?_⟩
    simp [hx' i hij]

/-- The positive pivot of each prefix divides the modulus. There
is a column mapping to it, with earlier coordinates reduced
modulo the modulus. -/
private theorem asp_triangular_column {k D : ℕ} (S : AddSubgroup (AspLattice k)) (hD : 0 < D)
    (hS : ∀ v : AspLattice k, (D : ℤ) • v ∈ S) (j : Fin k) :
    ∃ v : AspLattice k,
      v ∈ S ∧ 0 < v j ∧ v j ∣ (D : ℤ) ∧
      (∀ i, j < i → v i = 0) ∧ (∀ i, i < j → 0 ≤ v i ∧ v i < (D : ℤ)) ∧
      (∀ w ∈ S, (∀ i, j < i → w i = 0) → v j ∣ w j) := by
  let P := aspLatticePrefix S j
  let f : AspLattice k →+ ℤ :=
    { toFun := fun x => x j, map_zero' := rfl, map_add' := fun _ _ => rfl }
  obtain ⟨z,hz⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top
    Int.zmultiples_one (P.map f)
  have hz' : AddSubgroup.zmultiples (z.natAbs : ℤ) = P.map f := by
    simpa [Int.zmultiples_natAbs] using hz
  let d : ℤ := z.natAbs
  have hdP : d ∈ P.map f := by
    rw [← hz']
    exact AddSubgroup.mem_zmultiples _
  have hDP : (D : ℤ) ∈ P.map f := by
    let e : AspLattice k := Pi.single j 1
    refine ⟨(D : ℤ) • e, ⟨hS e, ?_⟩, ?_⟩
    · intro i hji
      change (D : ℤ) * e i = 0
      simp [e, ne_of_gt hji]
    · change (D : ℤ) * e j = D
      simp [e]
  have hdvd : d ∣ (D : ℤ) := by
    rw [← hz', Int.mem_zmultiples_iff] at hDP
    exact hDP
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  have hdp : 0 < d := by
    have hdn : d ≠ 0 := by
      intro h
      have hc : (0 : ℤ) ∣ (D : ℤ) := h ▸ hdvd
      exact hD'.ne' (zero_dvd_iff.mp hc)
    exact lt_of_le_of_ne (Int.natCast_nonneg _) hdn.symm
  obtain ⟨v,hv,hvj⟩ := hdP
  change v j = d at hvj
  obtain ⟨hvS,hvz⟩ := (show v ∈ S ∧ ∀ i, j < i → v i = 0 from hv)
  let u : AspLattice k := fun i => if i < j then v i / (D : ℤ) else 0
  let w := v - (D : ℤ) • u
  have hwj : w j = d := by
    change v j - (D : ℤ) * (if j < j then v j / (D : ℤ) else 0) = d
    simp [hvj]
  refine ⟨w,S.sub_mem hvS (hS u), hwj.symm ▸ hdp, hwj.symm ▸ hdvd, ?_, ?_, ?_⟩
  · intro i hij
    change v i - (D : ℤ) * (if i < j then v i / (D : ℤ) else 0) = 0
    simp [hvz i hij, not_lt_of_ge hij.le]
  · intro i hij
    have hwi : w i = v i % (D : ℤ) := by
      change v i - (D : ℤ) * (if i < j then v i / (D : ℤ) else 0) = _
      rw [ite_eq_left hij]
      have he := Int.emod_add_mul_ediv (v i) (D : ℤ)
      omega
    rw [hwi]
    exact ⟨Int.emod_nonneg _ hD'.ne', Int.emod_lt_of_pos _ hD'⟩
  · intro t ht htz
    have hmem : t j ∈ P.map f := ⟨t,⟨ht,htz⟩,rfl⟩
    rw [← hz', Int.mem_zmultiples_iff] at hmem
    simpa only [hwj] using hmem

/-- The modulus-scaled identity in a lattice gives triangular
generators with bounded entries. Their additive span is exactly
the original subgroup. -/
theorem asp_bounded_triangular_generators {k D : ℕ} (S : AddSubgroup (AspLattice k)) (hD : 0 < D)
    (hS : ∀ v : AspLattice k, (D : ℤ) • v ∈ S) :
    ∃ B : Fin k → AspLattice k,
      (∀ j, B j ∈ S ∧ 0 < B j j ∧ B j j ∣ (D : ℤ)) ∧
      (∀ j i, j < i → B j i = 0) ∧
      (∀ j i, i < j → 0 ≤ B j i ∧ B j i < (D : ℤ)) ∧
      AddSubgroup.closure (Set.range B) = S := by
  choose B hB using asp_triangular_column S hD hS
  let C := AddSubgroup.closure (Set.range B)
  have hin (j : Fin k) : B j ∈ C := AddSubgroup.subset_closure ⟨j,rfl⟩
  have hlift (m : ℕ) :
      m ≤ k → ∀ v ∈ S, (∀ i : Fin k, m ≤ i.val → v i = 0) → v ∈ C := by
    induction m with
    | zero =>
      intro _ v _ hv
      have hv₀ : v = 0 := funext fun i => hv i (Nat.zero_le _)
      rw [hv₀]
      exact C.zero_mem
    | succ m ih =>
      intro hm v hv hz
      let j : Fin k := ⟨m, by omega⟩
      have hdiv := (hB j).2.2.2.2.2 v hv (fun i hi => hz i (by exact hi))
      obtain ⟨t,ht⟩ := hdiv
      let v' := v - t • B j
      have hv' : v' ∈ S := S.sub_mem hv (S.zsmul_mem (hB j).1 t)
      have hzero : ∀ i : Fin k, m ≤ i.val → v' i = 0 := by
        intro i hi
        change v i - t * B j i = 0
        by_cases he : i.val = m
        · have he' : i = j := Fin.ext he
          subst i
          rw [ht, mul_comm (B j j), sub_self]
        · have hj : j < i := by
            change m < i.val
            omega
          rw [hz i (by omega), (hB j).2.2.2.1 i hj, mul_zero, sub_self]
      have hC : v' ∈ C := ih (by omega) v' hv' hzero
      have hsum : v' + t • B j = v := sub_add_cancel _ _
      rw [← hsum]
      exact C.add_mem hC (C.zsmul_mem (hin j) t)
  refine ⟨B, fun j => ⟨(hB j).1,(hB j).2.1,(hB j).2.2.1⟩,
    fun j => (hB j).2.2.2.1, fun j => (hB j).2.2.2.2.1, ?_⟩
  refine le_antisymm ?_ ?_
  · apply (AddSubgroup.closure_le S).2
    rintro _ ⟨j,rfl⟩
    exact (hB j).1
  · intro v hv
    exact hlift k le_rfl v hv (fun i hi => False.elim (Nat.not_le_of_lt i.isLt hi))

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
