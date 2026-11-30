/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Mathlib.Tactic.FinCases
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.PairedAccess
public import QatlibTests.GslwPairedAccessCoreRegression

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open QatlibTests.GslwPairedAccessCoreRegression.PairedAccessFixtures
open QatlibTests.GslwPairedAccessCoreRegression
open Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QsvtCore.PhaseExistence
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BlockEncoding.EncodingCore

/-!
# Strict consumers of the executed sparse-access word

This file is the strict anchor of the construction package
`Concepts-GSLW-PAIRED-ACCESS` of Gilyen–Su–Low–Wiebe, *Quantum singular value
transformation and beyond*, arXiv:1806.01838v1, Lemma 48 (*Block-encoding of
sparse-access matrices*).

It consumes the package's own construction on concrete instances: the exchange
matrix `[[0, 1], [1, 0]]` (every row and every column carries one legal slot and
one padding slot), the zero matrix (no legal slot at all, every slot padded) and
the all-ones matrix (every entry equal, so the value oracle returns duplicate
values).  The checks are applications of the package's own theorems on those
instances — the reversible completion of the position tables, the interpreter and
its legal-address and padding laws, the inverse direction of the reversible
accesses, the ledger of the executed word and the classical bit cost of its table
reads — and the no-access unidentifiability counterexample of the unknown
positive operator — not `#check`, `True` or placeholder propositions.

The former Dev test module of this file and the retained imports of the frozen
anchor are preserved; the declarations below live in their own namespace so that
they do not collide with the frozen anchor.
-/

namespace QatlibTests.GslwPairedAccessRegression

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The exchange matrix `[[0, 1], [1, 0]]` of the source's Lemma 48, given by the
two position oracles and the value oracle.  Every row and every column carries
one legal slot and one padding slot. -/
def exchangeAccess : SparseAccess (Fin 2) (Fin 2) 2 2 where
  rowPos i k :=
    if i.val = 0 then
      if k.val = 0 then (Sum.inl (1 : Fin 2)) else (Sum.inr (1 : Fin 2))
    else
      if k.val = 0 then (Sum.inl (0 : Fin 2)) else (Sum.inr (1 : Fin 2))
  colPos c j :=
    if j.val = 0 then
      if c.val = 0 then (Sum.inl (1 : Fin 2)) else (Sum.inr (1 : Fin 2))
    else
      if c.val = 0 then (Sum.inl (0 : Fin 2)) else (Sum.inr (1 : Fin 2))
  entry i o :=
    if i.val = 0 then (if o.val = 1 then (1 : ℂ) else 0)
    else (if o.val = 0 then (1 : ℂ) else 0)

/-- The exchange instance satisfies the source's legal-address conditions. -/
theorem exchangeAccess_legal : SparseAccessLegal exchangeAccess := by
  constructor
  · decide
  · decide
  · intro i k o hk
    fin_cases i <;> fin_cases k <;> fin_cases o <;> simp [exchangeAccess] at hk ⊢
  · intro i o hne
    fin_cases i <;> fin_cases o <;> simp [exchangeAccess] at hne ⊢
  · intro j c i hk
    fin_cases j <;> fin_cases c <;> fin_cases i <;> simp [exchangeAccess] at hk ⊢
  · intro j i hne
    fin_cases j <;> fin_cases i <;> simp [exchangeAccess] at hne ⊢
  · intro i o
    fin_cases i <;> fin_cases o <;> simp [exchangeAccess]
  · decide
  · decide

/-- The completed row position table of the exchange instance is a permutation of
the column-address register: the reversible access of the source's `O_r`. -/
theorem exchangeAccess_rowTable_bijective (i : Fin 2) :
    Function.Bijective (rowTable exchangeAccess exchangeAccess_legal i) :=
  ⟨rowTableFun_injective exchangeAccess exchangeAccess_legal i,
    rowTableFun_surjective exchangeAccess exchangeAccess_legal i⟩

/-- The completed column position table of the exchange instance is a permutation
of the row-address register: the reversible access of the source's `O_c`. -/
theorem exchangeAccess_colTable_bijective (j : Fin 2) :
    Function.Bijective (colTable exchangeAccess exchangeAccess_legal j) :=
  ⟨colTableFun_injective exchangeAccess exchangeAccess_legal j,
    colTableFun_surjective exchangeAccess exchangeAccess_legal j⟩

/-- The reversible row access reads the frozen table on the slots, and its inverse
direction reads the addressing slot back. -/
theorem exchangeAccess_rowTable_reads :
    (rowTable exchangeAccess exchangeAccess_legal 0) (.inr 0) = .inl 1 ∧
      (rowTable exchangeAccess exchangeAccess_legal 1) (.inr 0) = .inl 0 ∧
      (rowTable exchangeAccess exchangeAccess_legal 0).symm (.inl 1) = .inr 0 ∧
      (rowTable exchangeAccess exchangeAccess_legal 1).symm (.inl 0) = .inr 0 := by
  refine ⟨rowTable_apply_slot exchangeAccess exchangeAccess_legal 0 0,
    rowTable_apply_slot exchangeAccess exchangeAccess_legal 1 0, ?_, ?_⟩
  · have h : ∃ kx : Fin 2, exchangeAccess.rowPos 0 kx = .inl 1 := ⟨0, rfl⟩
    rw [rowTable_symm_apply_inl exchangeAccess exchangeAccess_legal 0 1 h]
    congr 1
    exact (rowSlotOfAddr_unique exchangeAccess exchangeAccess_legal 0 1 h 0 rfl).symm
  · have h : ∃ kx : Fin 2, exchangeAccess.rowPos 1 kx = .inl 0 := ⟨0, rfl⟩
    rw [rowTable_symm_apply_inl exchangeAccess exchangeAccess_legal 1 0 h]
    congr 1
    exact (rowSlotOfAddr_unique exchangeAccess exchangeAccess_legal 1 0 h 0 rfl).symm

/-- The interpreter reads the slot of a nonzero entry back and reports no slot at
a vanishing entry: the legal-address handling of the source. -/
theorem exchangeAccess_interpreter :
    rowUnlookup exchangeAccess exchangeAccess_legal 0 1 = some 0 ∧
      rowUnlookup exchangeAccess exchangeAccess_legal 0 0 = none ∧
      colUnlookup exchangeAccess exchangeAccess_legal 1 0 = some 0 ∧
      colUnlookup exchangeAccess exchangeAccess_legal 0 0 = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rowUnlookup_eq_some exchangeAccess exchangeAccess_legal 0 1 (by simp [exchangeAccess])]
    congr 1
    exact (rowSlotOf_unique exchangeAccess exchangeAccess_legal 0 1 (by simp [exchangeAccess])
      0 (by simp [exchangeAccess])).symm
  · exact rowUnlookup_eq_none exchangeAccess exchangeAccess_legal 0 0 (by simp [exchangeAccess])
  · rw [colUnlookup_eq_some exchangeAccess exchangeAccess_legal 1 0 (by simp [exchangeAccess])]
    congr 1
    exact (colSlotOf_unique exchangeAccess exchangeAccess_legal 1 0 (by simp [exchangeAccess])
      0 (by simp [exchangeAccess])).symm
  · exact colUnlookup_eq_none exchangeAccess exchangeAccess_legal 0 0 (by simp [exchangeAccess])

/-- The padding convention of the source keeps the padded addresses outside the
matrix index range: on the exchange instance the second slot of every row and of
every column is a padded address. -/
theorem exchangeAccess_padding :
    ¬ (∃ o : Fin 2, exchangeAccess.rowPos 0 1 = .inl o) ∧
      ¬ (∃ i : Fin 2, exchangeAccess.colPos 1 1 = .inl i) := by
  refine ⟨rowLookup_padding_not_legal exchangeAccess exchangeAccess_legal 0 1 1 (by rfl),
    colLookup_padding_not_legal exchangeAccess exchangeAccess_legal 1 1 1 (by rfl)⟩

/-- The zero matrix: no slot of any row is legal, and every slot is a padding
slot.  This is the degenerate branch of the interpreter. -/
def zeroAccess : SparseAccess (Fin 2) (Fin 2) 2 2 where
  rowPos _ k := Sum.inr k
  colPos c _ := Sum.inr c
  entry _ _ := 0

/-- The zero instance satisfies the source's legal-address conditions. -/
theorem zeroAccess_legal : SparseAccessLegal zeroAccess := by
  constructor
  · intro _ k k' hk
    simp [zeroAccess] at hk
    subst hk
    rfl
  · intro _ c c' hc
    simp [zeroAccess] at hc
    subst hc
    rfl
  · intro _ _ _ hk
    simp [zeroAccess] at hk
  · intro _ _ hne
    simp [zeroAccess] at hne
  · intro _ _ _ hk
    simp [zeroAccess] at hk
  · intro _ _ hne
    simp [zeroAccess] at hne
  · intro _ _
    simp [zeroAccess]
  · intro _ k k' hk
    simp [zeroAccess] at hk
    subst hk
    rfl
  · intro _ c c' hc
    simp [zeroAccess] at hc
    subst hc
    rfl

/-- On the zero matrix the interpreter reports no slot at every legal address,
and the reversible accesses fix every legal address. -/
theorem zeroAccess_interpreter :
    rowUnlookup zeroAccess zeroAccess_legal 0 0 = none ∧
      rowUnlookup zeroAccess zeroAccess_legal 1 1 = none ∧
      (rowTable zeroAccess zeroAccess_legal 0) (.inl 0) = .inl 0 ∧
      (colTable zeroAccess zeroAccess_legal 1) (.inl 1) = .inl 1 := by
  refine ⟨rowUnlookup_eq_none zeroAccess zeroAccess_legal 0 0 (by simp [zeroAccess]),
    rowUnlookup_eq_none zeroAccess zeroAccess_legal 1 1 (by simp [zeroAccess]), ?_, ?_⟩
  · exact rowTable_inl_of_unaddressed zeroAccess zeroAccess_legal 0 0 (by
      simp [zeroAccess])
  · exact colTable_inl_of_unaddressed zeroAccess zeroAccess_legal 1 1 (by
      simp [zeroAccess])

/-- The all-ones matrix: every entry of the matrix carries the same value, so the
value oracle returns duplicate values on every pair. -/
def duplicateAccess : SparseAccess (Fin 2) (Fin 2) 2 2 where
  rowPos _ k := if k.val = 0 then (Sum.inl (0 : Fin 2)) else (Sum.inl (1 : Fin 2))
  colPos c _ := if c.val = 0 then (Sum.inl (0 : Fin 2)) else (Sum.inl (1 : Fin 2))
  entry _ _ := 1

/-- The all-ones instance satisfies the source's legal-address conditions. -/
theorem duplicateAccess_legal : SparseAccessLegal duplicateAccess := by
  constructor
  · decide
  · decide
  · intro i k o hk
    fin_cases i <;> fin_cases k <;> fin_cases o <;> simp [duplicateAccess] at hk ⊢
  · intro i o hne
    fin_cases i <;> fin_cases o <;> simp [duplicateAccess] at hne ⊢
  · intro j c i hk
    fin_cases j <;> fin_cases c <;> fin_cases i <;> simp [duplicateAccess] at hk ⊢
  · intro j i hne
    fin_cases j <;> fin_cases i <;> simp [duplicateAccess] at hne ⊢
  · intro i o
    fin_cases i <;> fin_cases o <;> simp [duplicateAccess]
  · decide
  · decide

/-- On the all-ones matrix every legal address is addressed, the interpreter
reports a slot at every legal address, and the value oracle returns the same
value at every pair. -/
theorem duplicateAccess_interpreter :
    rowUnlookup duplicateAccess duplicateAccess_legal 0 0 = some 0 ∧
      rowUnlookup duplicateAccess duplicateAccess_legal 1 1 = some 1 ∧
      duplicateAccess.entry 0 0 = duplicateAccess.entry 1 1 := by
  refine ⟨?_, ?_, rfl⟩
  · rw [rowUnlookup_eq_some duplicateAccess duplicateAccess_legal 0 0 (by simp [duplicateAccess])]
    congr 1
    exact (rowSlotOf_unique duplicateAccess duplicateAccess_legal 0 0 (by simp [duplicateAccess])
      0 (by simp [duplicateAccess])).symm
  · rw [rowUnlookup_eq_some duplicateAccess duplicateAccess_legal 1 1 (by simp [duplicateAccess])]
    congr 1
    exact (rowSlotOf_unique duplicateAccess duplicateAccess_legal 1 1 (by simp [duplicateAccess])
      1 (by simp [duplicateAccess])).symm

/-- The ledger of the executed word: one row position access, one column position
access, one value access and two fixed gate steps. -/
theorem completion_ledger :
    wordCost encodingWordKinds =
      { rowQueries := 1, colQueries := 1, valueQueries := 1, gateCount := 2 } :=
  encodingWord_ledger

/-- The classical bit cost of the executed word: the bits of the two position
table entries that the word reads. -/
theorem completion_bit_cost :
    classicalBitCost (Fin 2) (Fin 2) 2 2 = colAddressBits (Fin 2) 2 + rowAddressBits (Fin 2) 2 :=
  classicalBitCost_eq (Fin 2) (Fin 2) 2 2

/-- The classical bit cost of the executed word is positive on a nontrivial
instance: the word really reads table entries of a positive width. -/
theorem completion_bit_cost_pos :
    0 < classicalBitCost (Fin 2) (Fin 2) 2 2 := by
  unfold classicalBitCost colAddressBits rowAddressBits
  positivity

/-- **The no-access model of an unknown positive operator is unidentifiable**, on
the two-element data space: no access-independent synthesis can be correct on two
distinct positive operators. -/
theorem completion_noAccess_unidentifiable :
    ¬ ∃ (f : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ D : Matrix (Fin 2) (Fin 2) ℂ, D.PosSemidef → f D = D) ∧
        (∀ D D' : Matrix (Fin 2) (Fin 2) ℂ, D.PosSemidef → D'.PosSemidef → f D' = f D) :=
  noAccess_unidentifiable (Fin 2) 0 1 (by decide)

/-- The uniform preparation of the row slots sends the scratch column address to
the uniform superposition over the slots: the source's `D_{s_r}` is realized by
the executed word. -/
theorem completion_uniform_prep :
    (rowUniformPrep (O := Fin 2) 2 (by decide)) *ᵥ
        Qatlib.Foundations.PureStateMath.Ket (colScratch (Fin 2) 2 (by decide))
      = rowSlotUniform (Fin 2) 2 :=
  rowUniformPrep_mulVec_ket (O := Fin 2) 2 (by decide)

/-- The uniform preparation of the column slots sends the scratch row address to
the uniform superposition over the slots: the source's `D_{s_c}`. -/
theorem completion_uniform_prep_col :
    (colUniformPrep (I := Fin 2) 2 (by decide)) *ᵥ
        Qatlib.Foundations.PureStateMath.Ket (rowScratch (Fin 2) 2 (by decide))
      = colSlotUniform (Fin 2) 2 :=
  colUniformPrep_mulVec_ket (I := Fin 2) 2 (by decide)

/-- The reversible row access sends the slot of the exchange instance to its
address, and the coefficient of that address is the uniform amplitude of the
source. -/
theorem completion_row_access :
    (permMatrix (rowTable exchangeAccess exchangeAccess_legal 0) *ᵥ rowSlotUniform (Fin 2) 2)
        (Sum.inl 1) = (Real.sqrt 2 : ℂ)⁻¹ := by
  have hinj : Function.Injective (rowTable exchangeAccess exchangeAccess_legal 0) :=
    (rowTable exchangeAccess exchangeAccess_legal 0).injective
  refine permMatrix_mulVec_apply (rowTable exchangeAccess exchangeAccess_legal 0) hinj
    (rowSlotUniform (Fin 2) 2) (Sum.inl 1) (Sum.inr 0) ?_
  · rw [rowTable_apply_slot exchangeAccess exchangeAccess_legal 0 0]
    simp [exchangeAccess]

/-- The two rank-one effects of the two-element data space are distinct
positive operators: the concrete witness of the unidentifiability. -/
theorem completion_rankOne_distinct :
    rankOneEffect (Fin 2) 0 ≠ rankOneEffect (Fin 2) 1 :=
  rankOneEffect_ne (Fin 2) 0 1 (by decide)

end QatlibTests.GslwPairedAccessRegression
