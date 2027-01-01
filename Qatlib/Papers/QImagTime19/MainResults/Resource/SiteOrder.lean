/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.LocalSupport
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel

/-!
# Local wire labels for QITE synthesis

The true local matrix of an update in arXiv:1901.07653v3 acts on the
chosen physical sites. Reindex only that factor by consecutive labels
for gate synthesis. The environment retains all unselected input bits,
including in superpositions correlated with the chosen sites.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.SiteOrder

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open LocalSupport

variable {N : ℕ}

/-- A bijection from consecutive wire numbers to the actual selected sites. -/
def numbering (S : Finset (Fin N)) : Fin S.card ≃ S :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm

/-- The physical address of one consecutively numbered local wire. -/
def site (S : Finset (Fin N)) (i : Fin S.card) : Fin N := (numbering S i).val

/-- Every address in the local compiler belongs to the claimed support. -/
theorem site_mem (S : Finset (Fin N)) (i : Fin S.card) : site S i ∈ S :=
  (numbering S i).property

/-- Distinct local wires remain distinct on the full register. -/
theorem site_injective (S : Finset (Fin N)) : Function.Injective (site S) :=
  fun _ _ h => (numbering S).injective (Subtype.ext h)

/-- Every selected wire has a local label. -/
theorem site_surjective (S : Finset (Fin N)) {i : Fin N} (hi : i ∈ S) :
    ∃ k, site S k = i := by
  obtain ⟨k,hk⟩ := (numbering S).surjective ⟨i,hi⟩
  exact ⟨k,congrArg Subtype.val hk⟩

/-- Change the local address type from site labels to compiler labels. -/
def compact (S : Finset (Fin N)) : (S → Bool) ≃ Reg S.card where
  toFun x i := x (numbering S i)
  invFun x i := x ((numbering S).symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- Untouched environment, followed by the same selected sites in compiler order. -/
def layout (S : Finset (Fin N)) :
    Reg N ≃ ({i // i ∉ S} → Bool) × Reg S.card :=
  (splitSites S).trans (Equiv.prodCongr (Equiv.refl _) (compact S))

/-- The local bits are read from precisely the original physical addresses. -/
theorem local_bit (S : Finset (Fin N)) (x : Reg N) (i : Fin S.card) :
    (layout S x).2 i = x (site S i) := rfl

/-- The original and reindexed local matrices give the very same full operator. -/
theorem lift_relabel (S : Finset (Fin N)) (U : Matrix (S → Bool) (S → Bool) ℂ) :
    lift (layout S) (relabelGate (compact S) U) = lift (splitSites S) U := by
  ext x y
  change (if (splitSites S x).1 = (splitSites S y).1 then
    U ((compact S).symm (compact S (splitSites S x).2))
      ((compact S).symm (compact S (splitSites S y).2)) else 0) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

/-- Equality away from the support is exactly equality in the environment. -/
theorem unchanged_iff (S : Finset (Fin N)) (x y : Reg N) :
    (layout S x).1 = (layout S y).1 ↔ ∀ j ∉ S, x j = y j :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩

/-- Fixing all physical wires except one selected address fixes the
environment and all other local labels, and conversely. -/
theorem untouched_iff (S : Finset (Fin N)) (x y : Reg N) (i : Fin S.card) :
    (∀ j, j ≠ site S i → x j = y j) ↔ (layout S x).1 = (layout S y).1 ∧
      ∀ k, k ≠ i → (layout S x).2 k = (layout S y).2 k := by
  rw [unchanged_iff]
  constructor
  · intro h
    exact ⟨fun j hj => h j (fun he => hj (he.symm ▸ site_mem S i)),
      fun k hk => h _ ((site_injective S).ne hk)⟩
  · rintro ⟨h,hl⟩ j hj
    by_cases hm : j ∈ S
    · obtain ⟨k,rfl⟩ := site_surjective S hm
      exact hl k (fun he => hj (congrArg _ he))
    exact h j hm

/-- A physical update changes a single local bit without touching
any part of the environment. -/
theorem layout_update (S : Finset (Fin N)) (x : Reg N) (i : Fin S.card) (b : Bool) :
    layout S (Function.update x (site S i) b) =
      ((layout S x).1,Function.update (layout S x).2 i b) := by
  apply Prod.ext
  · apply (unchanged_iff S _ _).mpr
    intro j hj
    exact Function.update_of_ne (fun he : j = site S i => hj (he.symm ▸ site_mem S i)) _ _
  · funext j
    by_cases hj : j = i
    · subst j
      simp [local_bit]
    · change Function.update x (site S i) b (site S j) = Function.update (layout S x).2 i b j
      rw [Function.update_of_ne ((site_injective S).ne hj),Function.update_of_ne hj,local_bit]

end Qatlib.Papers.QImagTime19.MainResults.Resource.SiteOrder
