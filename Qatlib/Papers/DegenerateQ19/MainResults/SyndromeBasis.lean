/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Systematic encoding in a fixed syndrome fibre

[DegenerateQ19], Section 3.1, Eqs. (9) and (11), recover the unique
vector of a prescribed feasible syndrome whose information coordinates
are fixed. Pivot coordinates span the syndrome space; the complement
contains the information coordinates.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.DegenerateQ19.MainResults

open Matrix

/-- Binary vectors in the column register of the parity-check matrix. -/
abbrev Bits (I : Type*) := I → ZMod 2

variable {I R : Type*} [Fintype I]

/-- A pivot correction vanishes off the selected pivot columns. -/
def PivotSupported (pivots : Finset I) (x : Bits I) : Prop :=
  ∀ i, i ∉ pivots → x i = 0

/-- A pivot set is a basis when it spans all attainable syndromes and
its coordinate map has trivial kernel. -/
structure SyndromeBasis (H : Matrix R I (ZMod 2)) (pivots : Finset I) : Prop where
  spans : ∀ s ∈ Set.range H.mulVec, ∃ x, PivotSupported pivots x ∧ H.mulVec x = s
  independent : ∀ x, PivotSupported pivots x → H.mulVec x = 0 → x = 0

/-- A basis uniquely determines the pivot correction for a given residual syndrome. -/
theorem pivot_correction_unique {H : Matrix R I (ZMod 2)} {pivots : Finset I}
    (basis : SyndromeBasis H pivots) (x y : Bits I)
    (hx : PivotSupported pivots x) (hy : PivotSupported pivots y)
    (h : H.mulVec x = H.mulVec y) : x = y := by
  apply sub_eq_zero.mp
  apply basis.independent
  · intro i hi
    simp [hx i hi, hy i hi]
  · rw [Matrix.mulVec_sub, h, sub_self]

/-- A vector that preserves the supplied information bits and has the desired
feasible syndrome exists and is unique. -/
theorem exists_unique_syndrome_encoding (H : Matrix R I (ZMod 2)) (pivots : Finset I)
    (basis : SyndromeBasis H pivots) (s : Bits R) (hs : s ∈ Set.range H.mulVec)
    (hard : Bits I) :
    ∃! e, H.mulVec e = s ∧ ∀ i, i ∉ pivots → e i = hard i := by
  have hres : s - H.mulVec hard ∈ Set.range H.mulVec := by
    obtain ⟨v, rfl⟩ := hs
    exact ⟨v - hard, Matrix.mulVec_sub H v hard⟩
  obtain ⟨x, hx, hsyn⟩ := basis.spans _ hres
  have hexact : H.mulVec (x + hard) = s := by rw [Matrix.mulVec_add, hsyn, sub_add_cancel]
  refine ⟨x + hard, ⟨hexact, fun i hi => by simp [hx i hi]⟩, ?_⟩
  intro e he
  have hsupport : PivotSupported pivots (e - hard) := fun i hi => by simp [he.2 i hi]
  have hsame : H.mulVec (e - hard) = H.mulVec x := by rw [Matrix.mulVec_sub, he.1, hsyn]
  have heq := pivot_correction_unique basis (e - hard) x hsupport hx hsame
  rw [← heq, sub_add_cancel]

/-- The systematic encoder for the chosen information coordinates and syndrome. -/
noncomputable def syndromeEncode (H : Matrix R I (ZMod 2)) (pivots : Finset I)
    (basis : SyndromeBasis H pivots) (s : Bits R) (hs : s ∈ Set.range H.mulVec)
    (hard : Bits I) : Bits I :=
  Classical.choose (exists_unique_syndrome_encoding H pivots basis s hs hard)

/-- Agreement off the pivot coordinates and agreement of syndrome are exactly
the conditions for equality with the systematic encoding. -/
theorem syndrome_encode_iff (H : Matrix R I (ZMod 2)) (pivots : Finset I)
    (basis : SyndromeBasis H pivots) (s : Bits R) (hs : s ∈ Set.range H.mulVec)
    (hard e : Bits I) :
    (H.mulVec e = s ∧ ∀ i, i ∉ pivots → e i = hard i) ↔
      e = syndromeEncode H pivots basis s hs hard := by
  have henc := Classical.choose_spec (exists_unique_syndrome_encoding H pivots basis s hs hard)
  exact ⟨henc.2 e, fun h => h ▸ henc.1⟩

end Qatlib.Papers.DegenerateQ19.MainResults
