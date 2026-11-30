/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Mathlib.Tactic.FinCases
public import Qatlib.Concepts.BlockEncoding.EncodingCore.PairedPrepareAccess
public import Qatlib.Concepts.OperatorAccess.EncodedAccess
public import Qatlib.Concepts.QsvtCore.PhaseExistence.SparseAccessConstruction

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore

namespace QatlibTests.GslwPairedAccessCoreRegression
open Qatlib.Concepts.LcuPostselect.ScaledLCU.LCUFixedPoint
open Qatlib.Concepts.QsvtCore.PhaseExistence.SparseAccess
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QsvtCore.PhaseExistence
open Qatlib.Concepts.QsvtCore.PhaseExistence.SparseAccessStep
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.BlockEncoding.BlockEncoding

/-! # Strict consumer for the sparse-access construction of Gilyen–Su–Low–Wiebe

This file is the strict anchor of the sparse-access construction of Gilyen–Su–Low–Wiebe,
*Quantum singular value transformation and beyond*, arXiv:1806.01838v1, Lemma 48
(*Block-encoding of sparse-access matrices*, printed p. 43).

It consumes the construction on a concrete non-trivial instance: the
two-by-two exchange matrix `[[0, 1], [1, 0]]`, given by the two sparse-access
oracles of the source (a row position oracle and a column position oracle)
together with the value oracle, each row and each column carrying one legal slot
and one padding slot.  The checks are applications of the construction's own theorems
on that instance — the legal-address conditions, the lookup and unlookup counts,
the proposed instruction counters and support-derived point fields,
the normalization of the two prepared superpositions, the unitarity of
the two preparation operators, the isometry of the two encoding frames, the
corner identity of Lemma 48, and the compression packaging of that corner into
a projected unitary encoding, a block encoding and the bound on the
subnormalization factor — not `#check` or placeholder propositions.

The corner identity of Lemma 48 *is* established by this file: the check
`demoAccess_corner` applies the construction's corner theorem to the concrete
instance, and `demoAccess_compression_entry` evaluates the compressed matrix at
the point of the instance.  Import wiring alone would not establish it.
These algebraic tests do not implement position/value oracles or prove that
the instruction list evaluates to the constructed matrices. No effective
PREPARE, actual query bound or full persistent acceptance follows.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace PairedAccessFixtures

open Matrix Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.BlockEncoding.BlockEncoding
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator

/-- The concrete sparse-access instance: the exchange matrix
`[[0, 1], [1, 0]]` on two rows and two columns.  Every row and every column has
exactly one legal slot; the second slot carries the source's padding address. -/
def demoAccess : SparseAccess (Fin 2) (Fin 2) 2 2 where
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

/-- The concrete instance satisfies the source's legal-address conditions. -/
theorem demoAccess_legal : SparseAccessLegal demoAccess := by
  constructor
  · decide
  · decide
  · intro i k o hk
    fin_cases i <;> fin_cases k <;> fin_cases o <;> simp [demoAccess] at hk ⊢
  · intro i o hne
    fin_cases i <;> fin_cases o <;> simp [demoAccess] at hne ⊢
  · intro j c i hk
    fin_cases j <;> fin_cases c <;> fin_cases i <;> simp [demoAccess] at hk ⊢
  · intro j i hne
    fin_cases j <;> fin_cases i <;> simp [demoAccess] at hne ⊢
  · intro i o
    fin_cases i <;> fin_cases o <;> simp [demoAccess]
  · decide
  · decide

/-- The row position table of the concrete instance addresses the support of each
row exactly once: the lookup and unlookup counts of the source. -/
theorem demoAccess_lookup :
    rowLegalCount demoAccess 0 1 = 1 ∧ rowLegalCount demoAccess 1 0 = 1 ∧
      colLegalCount demoAccess 0 1 = 1 ∧ colLegalCount demoAccess 1 0 = 1 := by
  have h := rowLegalCount_eq demoAccess demoAccess_legal 0 1
  have h2 := rowLegalCount_eq demoAccess demoAccess_legal 1 0
  have h3 := colLegalCount_eq demoAccess demoAccess_legal 0 1
  have h4 := colLegalCount_eq demoAccess demoAccess_legal 1 0
  simp [demoAccess] at h h2 h3 h4
  exact ⟨h, h2, h3, h4⟩

/-- Count the proposed instruction labels. This test has no interpreter or
actual oracle realization premise. -/
theorem demoAccess_ledger :
    rowQueryCount encodingWord = 1 ∧ colQueryCount encodingWord = 1 ∧
      valueQueryCount encodingWord = 2 ∧ gateStepCount encodingWord = 3 :=
  encodingWord_ledger

/-- The two prepared superpositions of the concrete instance are unit vectors,
so that both preparation operators are unitary. -/
theorem demoAccess_preparations_unitary :
    leftPrep demoAccess (colScratch (Fin 2) 2 (by decide)) ∈
        Matrix.unitaryGroup (SparseWorkspace (Fin 2) (Fin 2) 2 2) ℂ ∧
      rightPrep demoAccess (rowScratch (Fin 2) 2 (by decide)) ∈
        Matrix.unitaryGroup (SparseWorkspace (Fin 2) (Fin 2) 2 2) ℂ := by
  refine ⟨leftPrep_unitary demoAccess demoAccess_legal (colScratch (Fin 2) 2 (by decide))
      (by decide), rightPrep_unitary demoAccess demoAccess_legal
      (rowScratch (Fin 2) 2 (by decide)) (by decide)⟩

/-- The two encoding frames of the concrete instance are isometries. -/
theorem demoAccess_frames_isometric :
    IsIsometry (leftFrame (I := Fin 2) (O := Fin 2) (sr := 2) (sc := 2)
      (colScratch (Fin 2) 2 (by decide))) ∧
      IsIsometry (rightFrame (I := Fin 2) (O := Fin 2) (sr := 2) (sc := 2)
        (rowScratch (Fin 2) 2 (by decide))) := by
  exact ⟨leftFrame_isIsometry (colScratch (Fin 2) 2 (by decide)),
    rightFrame_isIsometry (rowScratch (Fin 2) 2 (by decide))⟩

/-- The corner identity of the source's Lemma 48 on the concrete instance: the
composite of the adjoint of the left preparation with the right preparation
reproduces the entry of the matrix, scaled by the source's subnormalization
factor `√(s_r s_c)`.  Here the entry is the one of the exchange matrix at
`(0, 1)`, which is `1`. -/
theorem demoAccess_corner :
    ((leftPrep demoAccess (colScratch (Fin 2) 2 (by decide)))ᴴ
        * (rightPrep demoAccess (rowScratch (Fin 2) 2 (by decide))))
      (colScratch (Fin 2) 2 (by decide), (.inl 0, false))
      (.inl 1, (rowScratch (Fin 2) 2 (by decide), false))
      = demoAccess.entry 0 1 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
  exact sparse_corner demoAccess demoAccess_legal
    (colScratch (Fin 2) 2 (by decide)) (rowScratch (Fin 2) 2 (by decide))
    0 1 (by decide) (by decide)

/-- Support-derived numerical fields agree with instruction-list counters at
this nonzero point. This is not a same-word oracle-execution theorem. -/
theorem demoAccess_point_usage :
    pointUsage demoAccess 0 1 = encodingWordUsage ∧
      (encodingWordUsage).rowQueries = rowQueryCount encodingWord ∧
      (encodingWordUsage).colQueries = colQueryCount encodingWord ∧
      (encodingWordUsage).valueQueries = valueQueryCount encodingWord ∧
      (encodingWordUsage).gateCount = gateStepCount encodingWord :=
  encodingWord_ledger_eq_pointUsage demoAccess demoAccess_legal 0 1 (by simp [demoAccess])

/-- The assigned point fields at a zero entry vanish in their query slots.
This does not show that a coherent oracle word skips queries on that input. -/
theorem demoAccess_zero_usage :
    pointUsage demoAccess 0 0 = ⟨0, 0, 0, 2⟩ :=
  pointUsage_eq_zero demoAccess demoAccess_legal 0 0 (by simp [demoAccess])

/-- The three oracles of the source answer at the nonzero point `(0, 1)` of the
concrete instance: the row position oracle returns the address of the column
`1`, the column position oracle returns the address of the row `0`, and the
value oracle returns the entry `1` of the exchange matrix. -/
theorem demoAccess_point_answers :
    demoAccess.rowPos 0 (rowSlotOf demoAccess demoAccess_legal 0 1 (by simp [demoAccess]))
        = .inl 1 ∧
      demoAccess.colPos (colSlotOf demoAccess demoAccess_legal 1 0 (by simp [demoAccess])) 1
        = .inl 0 ∧
      demoAccess.entry 0 1 ≠ 0 :=
  point_oracle_answers demoAccess demoAccess_legal 0 1 (by simp [demoAccess])

/-- The compression of the source's coding word between the two frames is the
encoded matrix of the concrete instance. -/
theorem demoAccess_compression :
    compress (leftFrame (I := Fin 2) (O := Fin 2) (sr := 2) (sc := 2)
        (colScratch (Fin 2) 2 (by decide)))
        (sparseOperator demoAccess (colScratch (Fin 2) 2 (by decide))
          (rowScratch (Fin 2) 2 (by decide)))
        (rightFrame (I := Fin 2) (O := Fin 2) (sr := 2) (sc := 2)
          (rowScratch (Fin 2) 2 (by decide)))
      = SparseAccess.encoded demoAccess :=
  compress_sparseOperator_eq demoAccess demoAccess_legal
    (colScratch (Fin 2) 2 (by decide)) (rowScratch (Fin 2) 2 (by decide))
    (by decide) (by decide)

/-- The compressed matrix of the concrete instance carries the entry of the
exchange matrix divided by `α = √(s_r s_c) = 2`: the subnormalization of the
source's Lemma 48, evaluated. -/
theorem demoAccess_compression_entry :
    compress (leftFrame (I := Fin 2) (O := Fin 2) (sr := 2) (sc := 2)
        (colScratch (Fin 2) 2 (by decide)))
        (sparseOperator demoAccess (colScratch (Fin 2) 2 (by decide))
          (rowScratch (Fin 2) 2 (by decide)))
        (rightFrame (I := Fin 2) (O := Fin 2) (sr := 2) (sc := 2)
          (rowScratch (Fin 2) 2 (by decide))) 0 1 = 1 / 2 := by
  have h := compress_sparseOperator demoAccess demoAccess_legal
    (colScratch (Fin 2) 2 (by decide)) (rowScratch (Fin 2) 2 (by decide))
    0 1 (by decide) (by decide)
  rw [h]
  simp [demoAccess, sparseAlphaComplex]
  have hmul : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), pow_two]
  rw [← mul_inv, hmul]

/-- The source's construction is a projected unitary encoding of `A/α` on the
concrete instance. -/
theorem demoAccess_projected_encoding :
    ProjectedUnitaryEncoding (SparseAccess.encoded demoAccess)
      (sparseOperator demoAccess (colScratch (Fin 2) 2 (by decide))
        (rowScratch (Fin 2) 2 (by decide)))
      (leftFrame (I := Fin 2) (O := Fin 2) (sr := 2) (sc := 2)
        (colScratch (Fin 2) 2 (by decide)))
      (rightFrame (I := Fin 2) (O := Fin 2) (sr := 2) (sc := 2)
        (rowScratch (Fin 2) 2 (by decide))) :=
  sparseProjectedUnitaryEncoding demoAccess demoAccess_legal
    (colScratch (Fin 2) 2 (by decide)) (rowScratch (Fin 2) 2 (by decide))
    (by decide) (by decide)

/-- The source's construction is a `(√(s_r s_c), 0)` block encoding of the
concrete instance: the source's Lemma 48 in the block-encoding form of the
source's framework, with the exact corner identity of this development. -/
theorem demoAccess_block_encoding :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (SparseAccess.matrix demoAccess)
      (sparseOperator demoAccess (colScratch (Fin 2) 2 (by decide))
        (rowScratch (Fin 2) 2 (by decide)))
      (leftFrame (I := Fin 2) (O := Fin 2) (sr := 2) (sc := 2)
        (colScratch (Fin 2) 2 (by decide)))
      (rightFrame (I := Fin 2) (O := Fin 2) (sr := 2) (sc := 2)
        (rowScratch (Fin 2) 2 (by decide)))
      (sparseAlpha 2 2) 0 :=
  sparseBlockEncoding demoAccess demoAccess_legal
    (colScratch (Fin 2) 2 (by decide)) (rowScratch (Fin 2) 2 (by decide))
    (by decide) (by decide)

/-- The source's subnormalization factor bounds the encoded matrix: on the
concrete instance the spectral norm of the exchange matrix is at most
`α = √(2 · 2) = 2`. -/
theorem demoAccess_alpha_bound :
    ‖SparseAccess.matrix demoAccess‖ ≤ sparseAlpha 2 2 :=
  sparseBlockEncoding_norm_le demoAccess demoAccess_legal
    (colScratch (Fin 2) 2 (by decide)) (rowScratch (Fin 2) 2 (by decide))
    (by decide) (by decide)

end PairedAccessFixtures

end QatlibTests.GslwPairedAccessCoreRegression
