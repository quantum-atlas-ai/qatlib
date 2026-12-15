/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Decoding.CodingDecoding.CssTesters.CodingDecodingCoreDefs
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.Module.Submodule.Equiv

@[expose] public section

/-!
# Logical Pauli classes and their weight

The undetectable labels form a binary submodule containing the stabilizer row space.
Logical labels are classes in the quotient of these two spaces. The weight of a class
is the minimum number of occupied physical sites among its representatives, with a
site occupied by both components counted once. The distance is infinite if there
are no nonzero classes. This construction describes Pauli labels modulo phase.
-/

namespace Qatlib.Concepts.ErrorCorrection.LogicalOps

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode

variable {ι ι' : Type*}

/-- The stabilizer row space `S` restricted to the space `K` of undetectable labels. -/
def stabilizersIn (K S : Submodule (ZMod 2) (PauliLabel ι)) : Submodule (ZMod 2) K :=
  S.comap K.subtype

/-- The space of undetectable labels modulo stabilizers, for `S ≤ K`. -/
abbrev LogicalSpace (K S : Submodule (ZMod 2) (PauliLabel ι)) :=
  K ⧸ stabilizersIn K S

variable {K S : Submodule (ZMod 2) (PauliLabel ι)}

/-- The quotient map identifies two undetectable labels exactly when their difference
belongs to the stabilizer space. -/
theorem logical_class_eq_iff (x y : K) :
    (Submodule.Quotient.mk x : LogicalSpace K S) = Submodule.Quotient.mk y ↔
      (x : PauliLabel ι) - y ∈ S :=
  Submodule.Quotient.eq (stabilizersIn K S)

/-- An undetectable representative is a stabilizer exactly when its logical class is zero. -/
theorem logical_class_eq_zero_iff (x : K) :
    (Submodule.Quotient.mk x : LogicalSpace K S) = 0 ↔ (x : PauliLabel ι) ∈ S :=
  Submodule.Quotient.mk_eq_zero (stabilizersIn K S)

variable [Fintype ι] [Fintype ι']

/-- The least physical support weight of a representative of a logical class. -/
noncomputable def logicalWeight (q : LogicalSpace K S) : ℕ∞ :=
  ⨅ x : {x : K // Submodule.Quotient.mk x = q},
    (pauliWeight x.1.1.1 x.1.1.2 : ℕ∞)

/-- Any undetectable representative gives an upper bound on its class weight. -/
theorem logical_weight_le (x : K) :
    logicalWeight (Submodule.Quotient.mk x : LogicalSpace K S) ≤
      (pauliWeight x.1.1 x.1.2 : ℕ∞) :=
  iInf_le _ (⟨x, rfl⟩ : {y : K // (Submodule.Quotient.mk y : LogicalSpace K S) =
    Submodule.Quotient.mk x})

/-- Every logical class has an undetectable representative attaining its weight. -/
theorem exists_weight_minimizer (q : LogicalSpace K S) :
    ∃ x : K, Submodule.Quotient.mk x = q ∧
      (pauliWeight x.1.1 x.1.2 : ℕ∞) = logicalWeight q := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (p := stabilizersIn K S) q
  let : Nonempty {x : K // Submodule.Quotient.mk x = q} := ⟨⟨x, hx⟩⟩
  obtain ⟨y, hy⟩ := ENat.exists_eq_iInf
    (fun y : {x : K // Submodule.Quotient.mk x = q} =>
      (pauliWeight y.1.1.1 y.1.1.2 : ℕ∞))
  exact ⟨y.1, y.2, hy⟩

/-- The only logical class of weight zero is the zero class. -/
theorem logical_weight_eq_zero_iff (q : LogicalSpace K S) : logicalWeight q = 0 ↔ q = 0 := by
  constructor
  · intro h
    obtain ⟨x, hx, hw⟩ := exists_weight_minimizer q
    have he : x.1 = 0 := by
      have hn : pauliWeight x.1.1 x.1.2 = 0 := by exact_mod_cast hw.trans h
      rw [pauliWeight, Finset.card_eq_zero] at hn
      have hs (i : ι) (hi : x.1.1 i ≠ 0 ∨ x.1.2 i ≠ 0) : False := by
        have hm : i ∈ Finset.univ.filter (fun j => x.1.1 j ≠ 0 ∨ x.1.2 j ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [hn] at hm
        exact Finset.notMem_empty _ hm
      exact Prod.ext (funext fun i => not_not.mp (fun hi => hs i (Or.inl hi)))
        (funext fun i => not_not.mp (fun hi => hs i (Or.inr hi)))
    rw [← hx]
    apply (logical_class_eq_zero_iff x).mpr
    rw [he]
    exact S.zero_mem
  · rintro rfl
    apply le_antisymm _ bot_le
    simpa [pauliWeight] using (logical_weight_le (S := S) (0 : K))

/-- The distance is the least weight of a nonzero logical class, with infinity for an
empty set of nonzero classes. -/
noncomputable def logicalDistance (K S : Submodule (ZMod 2) (PauliLabel ι)) : ℕ∞ :=
  ⨅ q : {q : LogicalSpace K S // q ≠ 0}, logicalWeight q.1

/-- Every nonzero logical class bounds the distance by its minimum representative weight. -/
theorem logical_distance_le_class (q : LogicalSpace K S) (hq : q ≠ 0) :
    logicalDistance K S ≤ logicalWeight q :=
  iInf_le _ (⟨q, hq⟩ : {q : LogicalSpace K S // q ≠ 0})

/-- An undetectable label outside the stabilizer space witnesses a distance upper bound. -/
theorem logical_distance_le (x : K) (hx : (x : PauliLabel ι) ∉ S) :
    logicalDistance K S ≤ (pauliWeight x.1.1 x.1.2 : ℕ∞) :=
  (logical_distance_le_class _ (mt (logical_class_eq_zero_iff x).mp hx)).trans
    (logical_weight_le x)

/-- A distance threshold holds exactly when all lighter undetectable labels are stabilizers. -/
theorem le_logical_distance_iff (d : ℕ∞) :
    d ≤ logicalDistance K S ↔ ∀ x : K,
      (pauliWeight x.1.1 x.1.2 : ℕ∞) < d → (x : PauliLabel ι) ∈ S := by
  constructor
  · intro hd x hw
    by_contra hx
    exact (not_lt_of_ge (hd.trans (logical_distance_le x hx))) hw
  · intro lower
    apply le_iInf
    intro q
    obtain ⟨x, hx, hw⟩ := exists_weight_minimizer q.1
    rw [← hw]
    by_contra! h
    exact q.2 (hx.symm.trans ((logical_class_eq_zero_iff x).mpr (lower x h)))

/-- A distance lower bound can be checked on each small coordinate set by showing that
every undetectable label supported there is a stabilizer. -/
theorem le_logical_distance_iff_support (d : ℕ∞) :
    d ≤ logicalDistance K S ↔ ∀ T : Finset ι, (T.card : ℕ∞) < d →
      ∀ x : K, (∀ i ∉ T, x.1.1 i = 0 ∧ x.1.2 i = 0) → (x : PauliLabel ι) ∈ S := by
  classical
  rw [le_logical_distance_iff]
  constructor
  · intro h T hT x hsupport
    apply h x
    refine lt_of_le_of_lt ?_ hT
    apply ENat.natCast_le_natCast.mpr
    apply Finset.card_le_card
    intro i hi
    by_contra hout
    rcases hsupport i hout with ⟨hX, hZ⟩
    exact (Finset.mem_filter.mp hi).2.elim (fun hne => hne hX) (fun hne => hne hZ)
  · intro h x hx
    apply h (Finset.univ.filter fun i => x.1.1 i ≠ 0 ∨ x.1.2 i ≠ 0) hx x
    intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] using hi

/-- The class distance agrees with the infimum over undetectable non-stabilizer labels. -/
theorem logical_distance_eq_sInf :
    logicalDistance K S =
      sInf {w : ℕ∞ | ∃ x : PauliLabel ι, x ∈ K ∧ x ∉ S ∧ (pauliWeight x.1 x.2 : ℕ∞) = w} := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨x, hxK, hxS, rfl⟩
    exact logical_distance_le ⟨x, hxK⟩ hxS
  · apply (le_logical_distance_iff _).mpr
    intro x hw
    by_contra hx
    refine (not_lt_of_ge ?_) hw
    exact sInf_le ⟨x.1, x.2, hx, rfl⟩

/-- Coordinate reindexing acts simultaneously on both binary components. -/
def reindexLabel (p : ι' ≃ ι) : PauliLabel ι ≃ₗ[ZMod 2] PauliLabel ι' where
  toFun x := (x.1 ∘ p, x.2 ∘ p)
  invFun x := (x.1 ∘ p.symm, x.2 ∘ p.symm)
  left_inv x := by ext i <;> simp
  right_inv x := by ext i <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Permuting physical sites preserves the number of occupied sites of a label. -/
theorem pauli_weight_reindex (p : ι' ≃ ι) (x : PauliLabel ι) :
    pauliWeight (reindexLabel p x).1 (reindexLabel p x).2 = pauliWeight x.1 x.2 := by
  classical
  unfold pauliWeight
  apply Finset.card_equiv p
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

variable {K' S' : Submodule (ZMod 2) (PauliLabel ι')}

/-- A coordinate bijection transporting both subspaces induces a linear equivalence of
logical spaces. -/
def reindexLogical (p : ι' ≃ ι)
    (hK : K.map (reindexLabel p).toLinearMap = K')
    (hS : S.map (reindexLabel p).toLinearMap = S') :
    LogicalSpace K S ≃ₗ[ZMod 2] LogicalSpace K' S' := by
  let e := (reindexLabel p).ofSubmodules K K' hK
  refine Submodule.Quotient.equiv _ _ e ?_
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  change x ∈ stabilizersIn K S ↔ reindexLabel p x.1 ∈ S'
  rw [← hS, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  rfl

/-- The induced logical equivalence preserves minimum representative weight. -/
theorem logical_weight_reindex (p : ι' ≃ ι)
    (hK : K.map (reindexLabel p).toLinearMap = K')
    (hS : S.map (reindexLabel p).toLinearMap = S') (q : LogicalSpace K S) :
    logicalWeight (reindexLogical p hK hS q) = logicalWeight q := by
  let e := (reindexLabel p).ofSubmodules K K' hK
  let f := reindexLogical p hK hS
  have transport (x : K) : f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) := rfl
  change logicalWeight (f q) = logicalWeight q
  apply le_antisymm
  · obtain ⟨x, hx, hw⟩ := exists_weight_minimizer q
    rw [← hw, ← hx, transport, ← pauli_weight_reindex p x.1]
    exact logical_weight_le (e x)
  · obtain ⟨y, hy, hw⟩ := exists_weight_minimizer (f q)
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : (Submodule.Quotient.mk x : LogicalSpace K S) = q :=
      f.injective ((transport x).trans hy)
    rw [← hw, ← hx]
    change logicalWeight (Submodule.Quotient.mk x : LogicalSpace K S) ≤
      (pauliWeight (reindexLabel p x.1).1 (reindexLabel p x.1).2 : ℕ∞)
    rw [pauli_weight_reindex]
    exact logical_weight_le x

/-- A coordinate bijection transporting both subspaces preserves the distance, including
the infinite-distance case. -/
theorem logical_distance_reindex (p : ι' ≃ ι)
    (hK : K.map (reindexLabel p).toLinearMap = K')
    (hS : S.map (reindexLabel p).toLinearMap = S') :
    logicalDistance K' S' = logicalDistance K S := by
  let f := reindexLogical p hK hS
  apply le_antisymm
  · apply le_iInf
    intro q
    have hn : f q.1 ≠ 0 := fun h => q.2 (f.injective (h.trans f.map_zero.symm))
    rw [← logical_weight_reindex p hK hS]
    exact logical_distance_le_class (f q.1) hn
  · apply le_iInf
    intro q
    obtain ⟨x, hx⟩ := f.surjective q.1
    have hn : x ≠ 0 := fun h => q.2 (hx.symm.trans (h ▸ f.map_zero))
    rw [← hx, logical_weight_reindex p hK hS]
    exact logical_distance_le_class x hn

end Qatlib.Concepts.ErrorCorrection.LogicalOps
