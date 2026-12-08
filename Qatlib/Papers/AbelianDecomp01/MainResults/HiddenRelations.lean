/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianDecomp01.MainResults.Theorem7CyclicDecomposition
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

/-!
# Lifting hidden-subgroup relations to integer relations

In Algorithm 10 of [Cheung and Mosca, 2001][CheungMosca2001], the hidden subgroup
is the kernel of the group word on residue coordinates. Its lifted basis,
together with the coordinate-period columns, presents the original group.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.IntWordFraming.WordFraming
open Qatlib.Papers.AbelianDecomp01.MainResults

namespace Qatlib.Papers.AbelianDecomp01.MainResults

/-- Reduce each integer coordinate in the domain of the group oracle. -/
def residueCoordinates {k : ℕ} (q : ℕ) (v : Fin k → ℤ) : Fin k → ZMod q :=
  fun i => (v i : ZMod q)

/-- The original oracle sends the residue coordinates to the word in the given generators. -/
def residueRepresentativeWord {C : Type*} [AddCommGroup C] {k q : ℕ} (g : Vector C k)
    (v : Fin k → ZMod q) : C :=
  generatorWordMap g (fun i => ZMod.cast (v i))

/-- Two lifted vectors have the same residue coordinates exactly when their
difference is an integer multiple of the period in every coordinate. -/
theorem residue_coordinates_eq_iff {k : ℕ} (q : ℕ) (v w : Fin k → ℤ) :
    residueCoordinates q v = residueCoordinates q w ↔
      ∃ u : Fin k → ℤ, v = (q:ℤ) • u + w := by
  constructor
  · intro h
    have hd (i : Fin k) : (q:ℤ) ∣ v i - w i := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub (w i) (v i) q).mp
      exact (congrFun h i).symm
    choose u hu using hd
    refine ⟨u, funext fun i => ?_⟩
    change v i = (q:ℤ) * (u i) + w i
    linarith only [hu i]
  · rintro ⟨u, rfl⟩
    ext i
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).2
    refine ⟨-u i, ?_⟩
    change w i - ((q:ℤ)*u i+w i) = (q:ℤ)*(-u i)
    ring

/-- The actual group word agrees with evaluation on any integer representatives,
because the period kills every generator. -/
theorem residue_word_lift {C : Type*} [AddCommGroup C] {k q : ℕ} (g : Vector C k)
    (hQ : ∀ i : Fin k, (q:ℤ) • g[i.val] = 0) (v : Fin k → ℤ) :
    residueRepresentativeWord g (residueCoordinates q v) = generatorWordMap g v := by
  let w : Fin k → ℤ := fun i => ZMod.cast (residueCoordinates q v i)
  have h : residueCoordinates q v = residueCoordinates q w := by
    funext i
    exact (ZMod.intCast_zmod_cast (residueCoordinates q v i)).symm
  obtain ⟨u, hu⟩ := (residue_coordinates_eq_iff q v w).mp h
  change generatorWordMap g w = generatorWordMap g v
  rw [hu, map_add]
  have hz : generatorWordMap g ((q:ℤ) • u) = 0 := by
    rw [generatorWordMap_apply]
    apply Finset.sum_eq_zero
    intro i _
    change ((q:ℤ)*u i) • g[i.val] = 0
    rw [mul_comm, mul_smul, hQ i, smul_zero]
  rw [hz, zero_add]

/-- Every residue record has an integer lift. -/
theorem residue_coordinates_surjective {k : ℕ} (q : ℕ) :
    Function.Surjective (residueCoordinates (k := k) q) := by
  intro y
  exact ⟨fun i => ZMod.cast (y i), funext fun i => ZMod.intCast_zmod_cast (y i)⟩

/-- The original residue word acts as an additive group homomorphism. -/
def residueWordHom {C : Type*} [AddCommGroup C] {k q : ℕ} (g : Vector C k)
    (hQ : ∀ i : Fin k, (q:ℤ) • g[i.val] = 0) : (Fin k → ZMod q) →+ C where
  toFun := residueRepresentativeWord g
  map_zero' := by
    rw [show (0 : Fin k → ZMod q) = residueCoordinates q 0 by ext i; simp [residueCoordinates],
      residue_word_lift g hQ, map_zero]
  map_add' := by
    intro a b
    obtain ⟨x,rfl⟩ := residue_coordinates_surjective q a
    obtain ⟨y,rfl⟩ := residue_coordinates_surjective q b
    rw [show residueCoordinates q x + residueCoordinates q y = residueCoordinates q (x+y) by
      ext i
      exact (Int.cast_add (x i) (y i)).symm]
    rw [residue_word_lift g hQ, residue_word_lift g hQ, residue_word_lift g hQ, map_add]

/-- The residue-word oracle hides exactly its kernel: inputs have equal values
precisely when their difference is in the subgroup supplied to Algorithm 10. -/
theorem residue_word_hidden_subgroup {C : Type*} [AddCommGroup C] {k q : ℕ} (g : Vector C k)
    (hQ : ∀ i : Fin k, (q:ℤ) • g[i.val] = 0) (x y : Fin k → ZMod q) :
    residueRepresentativeWord g x = residueRepresentativeWord g y ↔ x - y ∈ (residueWordHom g hQ).ker := by
  change residueWordHom g hQ x = residueWordHom g hQ y ↔ residueWordHom g hQ (x-y) = 0
  rw [map_sub, sub_eq_zero]

/-- The largest generator order in one prime-power block is a common period
for all the generator words used by the source HSP. -/
theorem prime_power_word_period {C : Type*} [AddCommGroup C] {k : ℕ}
    (g : Vector C k) (p t : ℕ) (exponent : Fin k → ℕ)
    (horder : ∀ i, addOrderOf g[i.val] = p^(exponent i)) (ht : ∀ i, exponent i ≤ t) :
    ∀ i : Fin k, ((p^t : ℕ):ℤ) • g[i.val] = 0 := by
  intro i
  rw [natCast_zsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, horder i]
  exact pow_dvd_pow p (ht i)

/-- With the source generating set, every group element is an oracle value. -/
theorem residue_word_surjective {C : Type*} [AddCommGroup C] {k q : ℕ}
    (g : Vector C k) (hQ : ∀ i : Fin k, (q:ℤ) • g[i.val] = 0)
    (hgen : Function.Surjective (generatorWordMap g)) :
    Function.Surjective (residueWordHom g hQ) := by
  intro c
  obtain ⟨v,hv⟩ := hgen c
  exact ⟨residueCoordinates q v,(residue_word_lift g hQ v).trans hv⟩

/-- The quotient of the source oracle domain by its actual hidden subgroup
is the original group. -/
noncomputable def residueQuotientEquiv {C : Type*} [AddCommGroup C] {k q : ℕ}
    (g : Vector C k) (hQ : ∀ i : Fin k, (q:ℤ) • g[i.val] = 0)
    (hgen : Function.Surjective (generatorWordMap g)) :
    ((Fin k → ZMod q) ⧸ (residueWordHom g hQ).ker) ≃+ C :=
  QuotientAddGroup.quotientKerEquivOfSurjective (residueWordHom g hQ)
    (residue_word_surjective g hQ hgen)

/-- The actual integer relation matrix `[qI | A]`, with its period columns first. -/
def sourceRelationMatrix {k n : ℕ} (q : ℕ) (A : Matrix (Fin k) (Fin n) ℤ) :
    Matrix (Fin k) (Fin (k+n)) ℤ :=
  fun i => Fin.append (fun j => if i = j then (q:ℤ) else 0) (A i)

/-- The first block contributes multiples of the period, and the second contributes
the lifted combination of hidden-subgroup generators. -/
theorem source_relation_mulvec {k n : ℕ} (q : ℕ) (A : Matrix (Fin k) (Fin n) ℤ)
    (u : Fin k → ℤ) (w : Fin n → ℤ) :
    sourceRelationMatrix q A *ᵥ Fin.append u w = (q:ℤ) • u + A *ᵥ w := by
  ext i
  simp [sourceRelationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_add, ite_mul]

/-- The HSP output columns, interpreted in the residue coordinates, give exactly
the integer kernel of the original group word after adjoining `qI`. -/
theorem source_relation_iff {C : Type*} [AddCommGroup C] {k n q : ℕ}
    (g : Vector C k) (hQ : ∀ i : Fin k, (q:ℤ) • g[i.val] = 0)
    (A : Matrix (Fin k) (Fin n) ℤ)
    (hHSP : ∀ y : Fin k → ZMod q, residueRepresentativeWord g y = 0 ↔
      ∃ w : Fin n → ℤ, residueCoordinates q (A *ᵥ w) = y)
    (v : Fin k → ℤ) :
    generatorWordMap g v = 0 ↔ ∃ x, sourceRelationMatrix q A *ᵥ x = v := by
  rw [← residue_word_lift g hQ, hHSP]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨u,hu⟩ := (residue_coordinates_eq_iff q v (A *ᵥ w)).mp hw.symm
    exact ⟨Fin.append u w, (source_relation_mulvec q A u w).trans hu.symm⟩
  · rintro ⟨x,hx⟩
    let u := fun i : Fin k => x (Fin.castAdd n i)
    let w := fun j : Fin n => x (Fin.natAdd k j)
    have he : Fin.append u w = x := by
      funext i
      exact Fin.addCases (fun i => by simp [u,w]) (fun j => by simp [u,w]) i
    rw [← he, source_relation_mulvec] at hx
    exact ⟨w, ((residue_coordinates_eq_iff q v (A *ᵥ w)).mpr ⟨u,hx.symm⟩).symm⟩

/-- Algorithm 10's lifted relation matrix and original generating set satisfy
the exact validity predicate required by the constructive Smith recovery. -/
theorem source_hsp_presentation {C : Type*} [AddCommGroup C] {k n q : ℕ}
    (g : Vector C k) (hgen : Function.Surjective (generatorWordMap g))
    (hQ : ∀ i : Fin k, (q:ℤ) • g[i.val] = 0)
    (A : Matrix (Fin k) (Fin n) ℤ)
    (hHSP : ∀ y : Fin k → ZMod q, residueRepresentativeWord g y = 0 ↔
      ∃ w : Fin n → ℤ, residueCoordinates q (A *ᵥ w) = y) :
    (⟨matrixTable (sourceRelationMatrix q A),g⟩ : CompactAbelianPresentation C k (k+n)).Valid := by
  refine ⟨hgen, ?_⟩
  rw [tableMatrix_matrixTable]
  ext v
  exact source_relation_iff g hQ A hHSP v

/-- Once the actual oracle's hidden subgroup generators have been recovered,
the column lift followed by Theorem 7 gives a cyclic decomposition of the
original group with the stated generator orders. -/
theorem source_hsp_decomposes {C : Type*} [AddCommGroup C] [Finite C] {k n q : ℕ}
    (g : Vector C k) (hgen : Function.Surjective (generatorWordMap g))
    (hQ : ∀ i : Fin k, (q:ℤ) • g[i.val] = 0)
    (A : Matrix (Fin k) (Fin n) ℤ)
    (hHSP : ∀ y : Fin k → ZMod q, residueRepresentativeWord g y = 0 ↔
      ∃ w : Fin n → ℤ, residueCoordinates q (A *ᵥ w) = y) :
    let p : CompactAbelianPresentation C k (k+n) := ⟨matrixTable (sourceRelationMatrix q A),g⟩
    ∃ (gen : {r : Fin k // p.run.coeff r ≠ 1} → C)
      (φ : C ≃+ (∀ r : {r : Fin k // p.run.coeff r ≠ 1}, ZMod (p.run.coeff r))),
      (∀ r, φ (gen r) = Pi.single r 1) ∧
      (∀ r, addOrderOf (gen r) = p.run.coeff r) ∧
      Fintype.card {r : Fin k // p.run.coeff r ≠ 1} ≤ k := by
  exact source_theorem7_cyclic_direct_sum _ (source_hsp_presentation g hgen hQ A hHSP)

end Qatlib.Papers.AbelianDecomp01.MainResults
