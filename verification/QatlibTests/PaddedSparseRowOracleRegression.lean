/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.SparseEvo.RowOracle.FiniteRegisterAccess
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Sparse row access on a complex Hermitian example

The matrix has a nonreal off-diagonal pair, a nonzero diagonal entry, and an isolated
row. The first row lists its off-diagonal entry before its diagonal entry. The tests
exercise rectangular padding, conjugate reverse lookup, and finite register decoding.
-/

set_option warningAsError true
set_option autoImplicit false

namespace QatlibTests.PaddedSparseRowOracleRegression

open Qatlib.Concepts.SparseEvo.RowOracle
open scoped Matrix Matrix.Norms.L2Operator Qatlib.Concepts.SparseEvo.RowOracle

/-- A Hermitian matrix on three vertices with non-real edge weights and an isolated vertex. -/
private noncomputable def hamiltonian : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => if i = 0 ∧ j = 2 then Complex.I
    else if i = 2 ∧ j = 0 then -Complex.I else if i = 0 ∧ j = 0 then 2 else 0

/-- The imaginary edge weights are conjugate and the nonzero diagonal entry is real. -/
private theorem hamiltonian_hermitian : hamiltonian.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [hamiltonian, Complex.star_def]

/-- The row sizes are two, zero, and one. -/
private def degree (i : Fin 3) : ℕ := if i = 0 then 2 else if i = 1 then 0 else 1

/-- The off-diagonal entry of the first row comes first. -/
private def column (i : Fin 3) (k : ℕ) : Fin 3 := if i = 0 ∧ k = 0 then 2 else 0

/-- The listed active columns have nonzero weight. -/
private theorem entry_ne_zero (i : Fin 3) (k : Fin (degree i)) :
    hamiltonian i (column i k.val) ≠ 0 := by
  fin_cases i
  · change Fin 2 at k
    fin_cases k <;> norm_num [column, hamiltonian, Complex.I_ne_zero]
  · exact Fin.elim0 k
  · change Fin 1 at k
    fin_cases k
    norm_num [column, hamiltonian, Complex.I_ne_zero]

/-- The specified order includes exactly the nonzero columns. -/
private noncomputable def rows : RowOrdering hamiltonian 3 where
  degree := degree
  degree_le i := by fin_cases i <;> decide
  order i := Equiv.ofBijective (fun k => ⟨column i k.val, entry_ne_zero i k⟩) (by
    constructor
    · intro k l he
      have hc := congrArg Subtype.val he
      fin_cases i
      · change Fin 2 at k l
        fin_cases k <;> fin_cases l
        · rfl
        · exact False.elim ((by decide : (2 : Fin 3) ≠ 0) hc)
        · exact False.elim ((by decide : (0 : Fin 3) ≠ 2) hc)
        · rfl
      · exact Fin.elim0 k
      · change Fin 1 at k l
        exact @Subsingleton.elim (Fin 1) inferInstance k l
    · intro j
      obtain ⟨j, hj⟩ := j
      fin_cases i <;> fin_cases j
      all_goals norm_num [hamiltonian] at hj
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨0, by decide⟩, rfl⟩)

/-- The test ordering returns the specified column at each active index. -/
@[simp] private theorem rows_column (i : Fin 3) (k : Fin (rows.degree i)) :
    (rows.order i k).val = column i k.val := rfl

/-- The test ordering uses the explicit row sizes. -/
private theorem rows_degree (i : Fin 3) : rows.degree i = degree i := rfl

example : rows.query 0 0 = (2, Complex.I) ∧ rows.query 0 1 = (0, 2) := by
  exact ⟨rows.query_of_lt 0 0 (by decide), rows.query_of_lt 0 1 (by decide)⟩

example : rows.query 0 2 = (0, 0) ∧ rows.query 1 0 = (1, 0) :=
  ⟨rows.query_of_degree_le _ _ (by decide), rows.query_of_degree_le _ _ (by decide)⟩

example : ∃! k : Fin 3, rows.query 2 k = (0, -Complex.I) := by
  have h := rows.exists_unique_reverse_query hamiltonian_hermitian 0 0 (by decide)
  have hn : rows.neighbor 0 0 = 2 := rfl
  have hw : rows.weight 0 0 = Complex.I := rfl
  simpa only [hn, hw, Complex.star_def, Complex.conj_I] using h

example (v : Fin 3 → ℂ) : (hamiltonian *ᵥ v) 0 = Complex.I * v 2 + 2 * v 0 := by
  rw [rows.mul_vec_eq_sum_query, Fin.sum_univ_three]
  norm_num [RowOrdering.neighbor, RowOrdering.weight, RowOrdering.query, rows_degree, degree, column,
    hamiltonian]

example : ‖(WithLp.toLp 2 (rows.weight 0) : EuclideanSpace ℂ (Fin 3))‖ =
    ‖(WithLp.toLp 2 (hamiltonian 0) : EuclideanSpace ℂ (Fin 3))‖ :=
  rows.weight_euclidean_norm 0

/-- Store the three vertex labels in two bits. -/
private def label : Fin 3 ↪ BitVec 2 :=
  ⟨fun i => BitVec.ofNat 2 i.val, by
    intro i j h
    exact Fin.ext (by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i.val < 4 by omega),
      Nat.mod_eq_of_lt (show j.val < 4 by omega)] using congrArg BitVec.toNat h)⟩

/-- Codes for the nonzero approximate weights, with zero on padded records. -/
private def codes (i k : Fin 3) : BitVec 2 :=
  if i = 0 ∧ k = 0 then 1 else if i = 0 ∧ k = 1 then 2 else if i = 2 ∧ k = 0 then 3 else 0

/-- The diagonal code decodes to one, giving a genuine nonzero quantization error. -/
private noncomputable def decode (w : BitVec 2) : ℂ :=
  if w = 1 then Complex.I else if w = 2 then 1 else if w = 3 then -Complex.I else 0

/-- This table has entry error at most one and decodes every padded slot to zero. -/
private theorem codes_accurate : rows.WeightEncoding decode codes 1 := by
  have hw : ∀ i k : Fin 3, ‖decode (codes i k) - rows.weight i k‖ ≤ 1 := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      norm_num [decode, codes, RowOrdering.weight, RowOrdering.query, rows_degree, degree, column,
        hamiltonian]
  refine ⟨hw, ?_⟩
  intro i k hk
  fin_cases i <;> fin_cases k <;>
    norm_num [rows_degree, degree] at hk <;> norm_num [decode, codes]

example : rows.decodedMatrix decode codes 0 0 = 1 := by
  exact rows.decoded_matrix_of_active decode codes 0 1 (by decide)

example : ‖rows.decodedMatrix decode codes - hamiltonian‖ ≤ 3 := by
  have h := rows.decoded_matrix_op_norm_le decode codes (by norm_num) codes_accurate
  norm_num at h
  exact h

example : xorLookup (fun p : Fin 3 × Fin 3 => rowWord rows label codes p.1 p.2)
    ((0, 0), 0) = ((0, 0), 9) := by
  exact xor_lookup_clean (fun p : Fin 3 × Fin 3 => rowWord rows label codes p.1 p.2) (0, 0)

example : xorLookup (fun i : BitVec 2 => if i = 2 then (9 : BitVec 4) else 0)
    (2, 6) = (2, 15) := by decide

example : rowWord rows label codes 1 0 = (4 : BitVec 4) ∧ decode (codes 1 0) = 0 := by
  exact rows.row_word_of_padding label decode codes codes_accurate 1 0 (by decide)

example :
    coherentLookup (fun p : Fin 3 × Fin 3 => rowWord rows label codes p.1 p.2)
      (EuclideanSpace.single ((0, 0), 0) (1 : ℂ)) =
    EuclideanSpace.single ((0, 0), 9) (1 : ℂ) :=
  coherent_lookup_clean _ (0, 0)

example (ψ : EuclideanSpace ℂ ((Fin 3 × Fin 3) × BitVec 4)) :
    let U := coherentLookup (fun p : Fin 3 × Fin 3 => rowWord rows label codes p.1 p.2)
    U (U ψ) = ψ :=
  coherent_lookup_twice _ ψ

end QatlibTests.PaddedSparseRowOracleRegression
