/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Histories
public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Paths
public import Qatlib.Papers.QImagTime19.MainResults.LocalFilter

@[expose] public section

/-!
# From compressed wire records to computational paths

A physical filter acts as identity outside its support. In the path
expansion of Eq. (23) of arXiv:1901.07653v3, every history with a
change on an inactive wire therefore has zero weight.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset Matrix LocalSupport LocalFilter
open scoped ComplexConjugate

variable {N L : ℕ} {S : Fin L → Finset (Fin N)}

/-- The contraction enumerates pairs of short labels directly. -/
abbrev Labels (S : Fin L → Finset (Fin N)) (i : Fin N) := Code S i × Code S i

/-- A fixed filler for an unused coordinate. -/
def zeroLabels (S : Fin L → Finset (Fin N)) : Assignment (Labels S) :=
  fun _ => ((false, fun _ => false), (false, fun _ => false))

/-- The work bound applies to the explicitly enumerated short records. -/
theorem labels_le {r : ℕ} (hr : Load S r) (i : Fin N) :
    Fintype.card (Labels S i) ≤ 4 ^ (r+1) := by
  have he := Fintype.card_congr (Equiv.prodCongr (historyEquiv S i) (historyEquiv S i))
  exact he.symm.trans_le (alphabet hr i)

/-- Transpose the site-by-time records into a sequence of full basis states. -/
def unfoldPath (x : Assignment (Code S)) : Path (Bits N) L :=
  fun t i => atTime (x i) t

/-- No wire changes between adjacent times outside the current support. -/
def valid (S : Fin L → Finset (Fin N)) (p : Path (Bits N) L) : Prop :=
  ∀ (j : Fin L) i, i ∉ S j → p j.succ i = p j.castSucc i

/-- Every path generated from short records respects the physical supports. -/
theorem valid_path (x : Assignment (Code S)) : valid S (unfoldPath x) :=
  fun j i hi => (decode (x i)).property j hi

/-- The site records are uniquely determined by the global path. -/
theorem unfold_injective : Function.Injective (unfoldPath (S := S)) := by
  intro x y h
  funext i
  apply (historyEquiv S i).symm.injective
  exact Subtype.ext (funext fun t => congrFun (congrFun h t) i)

/-- Every admissible full path has a short record at every site. -/
theorem valid_representation {p : Path (Bits N) L} (h : valid S p) :
    ∃ x : Assignment (Code S), unfoldPath x = p := by
  let r (i : Fin N) : History S i := ⟨fun t => p t i, fun j => h j i⟩
  refine ⟨fun i => historyEquiv S i (r i), ?_⟩
  funext t i
  exact congrFun (congrArg Subtype.val ((historyEquiv S i).symm_apply_apply (r i))) t

/-- Interpret paired labels as the bra and ket computational histories. -/
def paths (x : Assignment (Labels S)) : Path (Bits N) L × Path (Bits N) L :=
  (unfoldPath (fun i => (x i).1), unfoldPath (fun i => (x i).2))

/-- Distinct paired labels yield distinct pairs of paths. -/
theorem paths_injective : Function.Injective (paths (S := S)) := by
  intro x y h
  have h₁ := unfold_injective (S := S) (congrArg Prod.fst h)
  have h₂ := unfold_injective (S := S) (congrArg Prod.snd h)
  exact funext fun i => Prod.ext (congrFun h₁ i) (congrFun h₂ i)

/-- Every pair of admissible paths is represented. -/
theorem paths_range {p : Path (Bits N) L × Path (Bits N) L}
    (h₁ : valid S p.1) (h₂ : valid S p.2) : p ∈ Set.range (paths (S := S)) := by
  obtain ⟨x,hx⟩ := valid_representation h₁
  obtain ⟨y,hy⟩ := valid_representation h₂
  exact ⟨fun i => (x i, y i), Prod.ext hx hy⟩

/-- A path with nonzero weight cannot violate the identity action on
the complement of any local filter. -/
theorem weight_valid {U : ℕ → Matrix (Bits N) (Bits N) ℂ} {u : Bits N → ℂ}
    (hs : ∀ j : Fin L, Supported (S j) (U j.val))
    {p : Path (Bits N) L} (h : weight U u p ≠ 0) : valid S p := by
  intro j i hi
  obtain ⟨A,hA⟩ := hs j
  have hu : U j.val (p j.succ) (p j.castSucc) ≠ 0 := by
    exact prod_ne_zero_iff.mp (right_ne_zero_of_mul h) j (mem_univ _)
  rw [hA, splitSites_apply] at hu
  split at hu
  · next he => exact congrFun he ⟨i,hi⟩
  exact (hu rfl).elim

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
