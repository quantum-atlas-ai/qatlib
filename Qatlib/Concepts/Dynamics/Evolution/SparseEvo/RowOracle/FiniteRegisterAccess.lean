/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.SparseEvo.RowOracle.PaddedRowEnumeration
public import Qatlib.Concepts.Linear.Sketches.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation

/-!
# Coherent access to finitely encoded sparse rows

The contents of a weight register are supplied finite words. A decoder and an error
contract relate these words to the exact complex weights. The label encoding is supplied
separately. Lookup is a reversible XOR permutation on dirty as well as clean target
registers, and its linear extension preserves the Euclidean norm of arbitrary superpositions.
The address can be any finite type, including a bit register with explicit handling of
unused codes. A lookup here is a black-box call. Gate synthesis, bit-time complexity,
and simulation error in trace distance are outside this model.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Concepts.SparseEvo.RowOracle

open scoped BigOperators

variable {α ι : Type*} {H : Matrix ι ι ℂ} {d a b : ℕ}

/-- Extend a table to every address word. Invalid addresses produce the zero record. -/
def extendTable (address : BitVec a → Option α) (table : α → BitVec b) :
    BitVec a → BitVec b :=
  fun x => (address x).elim 0 table

/-- A word that decodes to a valid address reads the corresponding table record. -/
theorem extend_table_of_valid (address : BitVec a → Option α) (table : α → BitVec b)
    {x : BitVec a} {i : α} (h : address x = some i) :
    extendTable address table x = table i := by
  simp [extendTable, h]

/-- An invalid address word acts trivially on the target register. -/
theorem xor_lookup_invalid_address (address : BitVec a → Option α) (table : α → BitVec b)
    {x : BitVec a} (h : address x = none) (y : BitVec b) :
    y ^^^ extendTable address table x = y := by
  simp [extendTable, h]

/-- XOR the table record into the target while preserving the address, as a permutation
on all basis labels. The same lookup serves as the inverse. -/
def xorLookup (table : α → BitVec b) : Equiv.Perm (α × BitVec b) where
  toFun x := (x.1, x.2 ^^^ table x.1)
  invFun x := (x.1, x.2 ^^^ table x.1)
  left_inv := fun (i, v) => by simp [BitVec.xor_assoc]
  right_inv := fun (i, v) => by simp [BitVec.xor_assoc]

/-- Finite enumeration of a word register by the natural values of its bit strings. -/
scoped instance wordFintype (b : ℕ) : Fintype (BitVec b) :=
  Fintype.ofEquiv (Fin (2 ^ b)) ⟨fun i => ⟨i⟩, BitVec.toFin, fun _ => rfl, fun ⟨_⟩ => rfl⟩

/-- A lookup into the clean target computes the encoded record. -/
theorem xor_lookup_clean (table : α → BitVec b) (i : α) :
    xorLookup table (i, 0) = (i, table i) := by
  simp [xorLookup]

/-- Applying the same lookup twice restores every address and target word. -/
theorem xor_lookup_twice (table : α → BitVec b) (x : α × BitVec b) :
    xorLookup table (xorLookup table x) = x :=
  (xorLookup table).left_inv x

/-- Encode the neighbor exactly via a label embedding, and append the supplied weight word. -/
def rowWord (r : RowOrdering H d) (label : ι ↪ BitVec a)
    (codes : ι → Fin d → BitVec b) (i : ι) (k : Fin d) : BitVec (a + b) :=
  (label (r.neighbor i k)) ++ (codes i k)

/-- The coherent extension of XOR lookup to the complex Hilbert space of the registers. -/
noncomputable def coherentLookup [Fintype α] (table : α → BitVec b) :
    EuclideanSpace ℂ (α × BitVec b) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × BitVec b) :=
  (EuclideanSpace.basisFun _ ℂ).equiv (EuclideanSpace.basisFun _ ℂ) (xorLookup table)

/-- The coherent lookup computes the record in the clean computational basis register. -/
theorem coherent_lookup_clean [Fintype α] [DecidableEq α] (table : α → BitVec b) (i : α) :
    coherentLookup table (EuclideanSpace.single (i, 0) (1 : ℂ)) =
      EuclideanSpace.single (i, table i) (1 : ℂ) := by
  simpa only [coherentLookup, EuclideanSpace.basisFun_apply, xor_lookup_clean] using
    (EuclideanSpace.basisFun (α × BitVec b) ℂ).equiv_apply_basis
      (EuclideanSpace.basisFun _ ℂ) (xorLookup table) (i, 0)

/-- Applying the coherent lookup twice uncomputes it on arbitrary joint superpositions. -/
theorem coherent_lookup_twice [Fintype α] (table : α → BitVec b)
    (ψ : EuclideanSpace ℂ (α × BitVec b)) :
    coherentLookup table (coherentLookup table ψ) = ψ := by
  have hs : (coherentLookup table).symm = coherentLookup table := by
    exact OrthonormalBasis.equiv_symm (EuclideanSpace.basisFun _ ℂ)
      (EuclideanSpace.basisFun _ ℂ) (xorLookup table)
  calc
    _ = (coherentLookup table).symm (coherentLookup table ψ) :=
      congrArg (fun U => U (coherentLookup table ψ)) hs.symm
    _ = ψ := (coherentLookup table).symm_apply_apply ψ

namespace RowOrdering

/-- Decoding a supplied weight table is accurate within one uniform entry tolerance,
with exact zero on all padded slots. -/
def WeightEncoding (r : RowOrdering H d) (decode : BitVec b → ℂ)
    (codes : ι → Fin d → BitVec b) (ε : ℝ) : Prop :=
  (∀ i k, ‖decode (codes i k) - r.weight i k‖ ≤ ε) ∧
    (∀ i k, r.degree i ≤ k.val → decode (codes i k) = 0)

/-- In a padded slot the word contains the row label and a weight word decoding to zero. -/
theorem row_word_of_padding (r : RowOrdering H d) (label : ι ↪ BitVec a) (decode : BitVec b → ℂ)
    (codes : ι → Fin d → BitVec b) {ε : ℝ} (h : r.WeightEncoding decode codes ε)
    (i : ι) (k : Fin d) (hk : r.degree i ≤ k.val) :
    rowWord r label codes i k = label i ++ codes i k ∧ decode (codes i k) = 0 := by
  exact ⟨by simp [rowWord, neighbor, r.query_of_degree_le i k hk], h.2 i k hk⟩

/-- The decoded matrix on the original support. This specification uses the support
equivalence to interpret the records and has no inverse-location cost guarantee. -/
noncomputable def decodedMatrix (r : RowOrdering H d) (decode : BitVec b → ℂ)
    (codes : ι → Fin d → BitVec b) : Matrix ι ι ℂ := by
  classical
  exact Matrix.of fun i j =>
    if h : H i j ≠ 0 then
      let k := (r.order i).symm ⟨j, h⟩
      decode (codes i ⟨k.val, k.isLt.trans_le (r.degree_le i)⟩)
    else 0

/-- Decoding creates no entries outside the original support. -/
theorem decoded_matrix_of_zero (r : RowOrdering H d) (decode : BitVec b → ℂ)
    (codes : ι → Fin d → BitVec b) {i j : ι} (h : H i j = 0) :
    r.decodedMatrix decode codes i j = 0 := by
  simp [decodedMatrix, h]

/-- In an active slot the decoded matrix entry agrees with the decoded weight word. -/
theorem decoded_matrix_of_active (r : RowOrdering H d) (decode : BitVec b → ℂ)
    (codes : ι → Fin d → BitVec b) (i : ι) (k : Fin d) (hk : k.val < r.degree i) :
    r.decodedMatrix decode codes i (r.neighbor i k) = decode (codes i k) := by
  simp [neighbor, r.query_of_lt i k hk, decodedMatrix, (r.order i ⟨k.val, hk⟩).property]

/-- The uniform slot tolerance bounds the error of every decoded matrix entry. -/
theorem decoded_matrix_entry_error_le (r : RowOrdering H d) (decode : BitVec b → ℂ)
    (codes : ι → Fin d → BitVec b) {ε : ℝ} (hε : 0 ≤ ε)
    (h : r.WeightEncoding decode codes ε) (i j : ι) :
    ‖r.decodedMatrix decode codes i j - H i j‖ ≤ ε := by
  by_cases hz : H i j = 0
  · simpa only [r.decoded_matrix_of_zero decode codes hz, hz, sub_zero, norm_zero] using hε
  · obtain ⟨k, hq, _⟩ := r.exists_unique_query i j hz
    have hw : r.weight i k = H i j := congrArg Prod.snd hq
    have hn : r.neighbor i k = j := congrArg Prod.fst hq
    have hk := (r.weight_ne_zero_iff i k).mp (by rwa [hw])
    rw [← hw, ← hn, r.decoded_matrix_of_active decode codes i k hk]
    exact h.1 i k

/-- The squared Euclidean row error equals the sum of squared decoding errors, including
the padded slots, whose errors are zero. -/
theorem sum_sq_decoded_error [Fintype ι] (r : RowOrdering H d) (decode : BitVec b → ℂ)
    (codes : ι → Fin d → BitVec b) {ε : ℝ} (h : r.WeightEncoding decode codes ε) (i : ι) :
    ∑ j, ‖r.decodedMatrix decode codes i j - H i j‖ ^ 2 =
      ∑ k : Fin d, ‖decode (codes i k) - r.weight i k‖ ^ 2 := by
  classical
  let f := fun j w => if w = 0 then (0 : ℝ) else ‖r.decodedMatrix decode codes i j - w‖ ^ 2
  calc
    _ = ∑ j, f j (H i j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hz : H i j = 0
      · simp [f, hz, r.decoded_matrix_of_zero decode codes hz]
      · simp [f, hz]
    _ = ∑ k : Fin d, f (r.neighbor i k) (r.weight i k) :=
      (r.sum_query i f (by simp [f])).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k.val < r.degree i
      · simp [f, (r.weight_ne_zero_iff i k).mpr hk, r.decoded_matrix_of_active decode codes i k hk]
      · simp [f, weight, h.2 i k (Nat.le_of_not_gt hk), r.query_of_degree_le i k (Nat.le_of_not_gt hk)]

open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

/-- A uniform slot error `ε` gives a Euclidean operator norm error at most
`√(N d) ε`, where `N` is the dimension and `d` the common slot budget.
This Frobenius estimate does not assume the decoded matrix remains Hermitian. -/
theorem decoded_matrix_op_norm_le {ι : Type} {H : Matrix ι ι ℂ}
    [Fintype ι] [DecidableEq ι] (r : RowOrdering H d)
    (decode : BitVec b → ℂ) (codes : ι → Fin d → BitVec b) {ε : ℝ} (hε : 0 ≤ ε)
    (h : r.WeightEncoding decode codes ε) :
    ‖r.decodedMatrix decode codes - H‖ ≤ Real.sqrt (Fintype.card ι * (d : ℝ)) * ε := by
  refine (spectral_operator_norm_le_frobenius (r.decodedMatrix decode codes - H)).trans ?_
  apply (sq_le_sq₀ (spectralFrobenius_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hε)).mp
  rw [spectralFrobenius_sq, mul_pow, Real.sq_sqrt (by positivity)]
  simp_rw [Matrix.sub_apply, ← Complex.sq_norm, r.sum_sq_decoded_error decode codes h]
  calc
    _ ≤ ∑ _ : ι, ∑ _ : Fin d, ε ^ 2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
        (sq_le_sq₀ (norm_nonneg _) hε).mpr (h.1 i k)
    _ = _ := by simp [mul_assoc]

end RowOrdering
end Qatlib.Concepts.SparseEvo.RowOracle
