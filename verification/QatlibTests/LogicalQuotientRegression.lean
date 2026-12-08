module

import Qatlib.Concepts.ErrorCorrection.LogicalOps.CssQuotient
import Qatlib.Concepts.ErrorCorrection.LogicalOps.SignedQuotient
import Qatlib.Papers.PerfectQEC96.FiveQubit

/-!
# Logical class weights for a four-qubit CSS code and the five-qubit code

The four-qubit code has both an X and a Z parity check. A two-site mixed Pauli
has nonzero class, its class is unchanged by adding a stabilizer, and swapping
an occupied and an unoccupied site preserves its weight. The five-qubit
example uses the actual non-CSS signed generators and their distance witness.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.LogicalQuotientRegression

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.ErrorCorrection.CssBuild
open Qatlib.Concepts.ErrorCorrection.ErrorClasses
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Papers.PerfectQEC96
open Qatlib.Concepts.ErrorCorrection.LogicalOps
open scoped Matrix

/-- The single parity check supported on all four sites. -/
private def parity : Matrix (Fin 1) (Fin 4) (ZMod 2) := fun _ _ => 1

/-- The all-site X and Z checks commute because their common support has even size. -/
private def parityCss : CssData (Fin 4) (Fin 1) (Fin 1) :=
  ⟨parity, parity, by decide +kernel⟩

/-- The Pauli label with both X and Z on the first two sites. -/
private def mixed : PauliLabel (Fin 4) := (![1, 1, 0, 0], ![1, 1, 0, 0])

/-- The all-site X stabilizer. -/
private def globalX : PauliLabel (Fin 4) := (fun _ => 1, 0)

/-- The nonzero global X check lies in the stabilizer row space. -/
private theorem global_x_mem : globalX ∈ stabilizerSpace parityCss := by
  change globalX.1 ∈ LinearMap.range parityᵀ.mulVecLin ∧
    globalX.2 ∈ LinearMap.range parityᵀ.mulVecLin
  exact ⟨⟨fun _ => 1, by decide +kernel⟩, ⟨0, by decide +kernel⟩⟩

/-- The mixed label is outside the stabilizer row space, whose X vectors are constant. -/
private theorem mixed_not_mem : mixed ∉ stabilizerSpace parityCss := by
  rintro ⟨⟨a, ha⟩, _⟩
  have h : parityᵀ *ᵥ a = mixed.1 := ha
  have hconst : (parityᵀ *ᵥ a) 0 = (parityᵀ *ᵥ a) 2 := rfl
  rw [h] at hconst
  exact (by decide : mixed.1 0 ≠ mixed.1 2) hconst

/-- The mixed label satisfies both parity checks. -/
private def mixedKer : cssUndetectable parityCss :=
  ⟨mixed, (mem_css_undetectable parityCss mixed).mpr (by decide +kernel)⟩

/-- The quotient class of the two-site mixed label. -/
private noncomputable def mixedClass : CssLogicalSpace parityCss :=
  Submodule.Quotient.mk mixedKer

/-- The mixed Pauli represents a nonzero logical operation. -/
private theorem mixed_class_ne_zero : mixedClass ≠ 0 :=
  mt (logical_class_eq_zero_iff mixedKer).mp mixed_not_mem

/-- A zero-syndrome label of weight below two must vanish for the four-qubit parity checks. -/
private theorem parity_excludes_single_site :
    ∀ v : PauliLabel (Fin 4), pauliSyndrome parityCss v = 0 →
      pauliWeight v.1 v.2 < 2 → v = 0 := by
  decide +kernel

/-- A nonzero stabilizer gives a distinct representative of the same logical class. -/
example :
    ∃ x : cssUndetectable parityCss, x ≠ mixedKer ∧
      (Submodule.Quotient.mk x : CssLogicalSpace parityCss) = mixedClass := by
  let s : cssUndetectable parityCss :=
    ⟨globalX, stabilizer_space_le_css_undetectable parityCss global_x_mem⟩
  refine ⟨s + mixedKer, ?_, (logical_class_eq_iff _ _).mpr ?_⟩
  · intro h
    have hs := add_right_cancel (h.trans (zero_add mixedKer).symm)
    exact (by decide : globalX ≠ 0) (congrArg Subtype.val hs)
  · change globalX + mixed - mixed ∈ stabilizerSpace parityCss
    simpa only [add_sub_cancel_right] using global_x_mem

/-- The four-qubit code has distance two by independent upper and lower certificates. -/
private theorem parity_distance : logicalDistance (cssUndetectable parityCss)
    (stabilizerSpace parityCss) = 2 := by
  apply le_antisymm
  · have h := logical_distance_le mixedKer mixed_not_mem
    have hw : pauliWeight mixed.1 mixed.2 = 2 := by decide
    simpa only [show mixedKer.1 = mixed from rfl, hw, Nat.cast_ofNat] using h
  · apply (le_logical_distance_iff _).mpr
    intro x hw
    have hx := parity_excludes_single_site x.1 ((mem_css_undetectable _ _).mp x.2)
      (by exact_mod_cast hw)
    rw [hx]
    exact Submodule.zero_mem _

/-- The class remains nonzero and of weight two after swapping two differently occupied sites. -/
example :
    let q := reindexCssLogical parityCss (Equiv.swap 0 2) mixedClass
    q ≠ 0 ∧ logicalWeight q = 2 := by
  dsimp only
  constructor
  · intro h
    apply mixed_class_ne_zero
    exact (reindexCssLogical parityCss (Equiv.swap 0 2)).injective
      (h.trans (LinearEquiv.map_zero _).symm)
  · rw [css_logical_weight_reindex]
    apply le_antisymm
    · have h := logical_weight_le (S := stabilizerSpace parityCss) mixedKer
      have hw : pauliWeight mixed.1 mixed.2 = 2 := by decide
      simpa only [mixedClass, show mixedKer.1 = mixed from rfl, hw, Nat.cast_ofNat] using h
    · rw [← parity_distance]
      exact logical_distance_le_class mixedClass mixed_class_ne_zero

/-- The original and permuted four-qubit check data both have CSS distance two. -/
example : cssDistance (reindexCss parityCss (Equiv.swap 0 2)) = 2 := by
  rw [css_distance_reindex, ← logical_distance_eq_css_distance, parity_distance]

/-- No nonzero logical Pauli is supported on the first site alone. -/
example (x : cssUndetectable parityCss) (hx : ∀ i : Fin 4, i ≠ 0 →
    x.1.1 i = 0 ∧ x.1.2 i = 0) : (x : PauliLabel (Fin 4)) ∈ stabilizerSpace parityCss := by
  have hd : (2 : ℕ∞) ≤ logicalDistance (cssUndetectable parityCss) (stabilizerSpace parityCss) :=
    parity_distance.ge
  exact (le_logical_distance_iff_support _).mp hd {0} (by decide) x (by simpa using hx)

/-- The full binary span of the five-qubit generators is undetectable. -/
example : sympSpan fiveGens ≤ generatorKernel fiveGens :=
  symp_span_le_generator_kernel fiveGens (by decide +kernel)

/-- The five-qubit witness represents a nonzero logical class of minimum weight three. -/
example :
    let x : generatorKernel fiveGens := ⟨fiveWit, (mem_generator_kernel _ _).mpr fiveWit_syn⟩
    let q : GeneratorLogicalSpace fiveGens := Submodule.Quotient.mk x
    q ≠ 0 ∧ logicalWeight q = 3 := by
  dsimp only
  have hq : (Submodule.Quotient.mk (⟨fiveWit, (mem_generator_kernel _ _).mpr fiveWit_syn⟩ :
      generatorKernel fiveGens) : GeneratorLogicalSpace fiveGens) ≠ 0 :=
    mt (logical_class_eq_zero_iff _).mp fiveWit_not
  refine ⟨hq, le_antisymm ?_ ?_⟩
  · have h := logical_weight_le (S := sympSpan fiveGens)
      (⟨fiveWit, (mem_generator_kernel _ _).mpr fiveWit_syn⟩ : generatorKernel fiveGens)
    change _ ≤ (sympWt fiveWit : ℕ∞) at h
    simpa only [fiveWit_wt, Nat.cast_ofNat] using h
  · rw [← five_dist, ← logical_distance_eq_stab_dist]
    exact logical_distance_le_class _ hq

end QatlibTests.LogicalQuotientRegression
