/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CyclicRecovery.AlgebraicOracle
public import Qatlib.Concepts.Information.States.TensorRegisters.RegisterModel.BinaryShift
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

/-!
# Coherent letter queries

A word has length-indexed positions. A letter query adds an encoded letter to an answer
register and its inverse subtracts that letter. A padded finite address register acts as
the identity at out-of-range addresses. Cyclic shifts reindex the word and both sides of
the query circuit. The classical ledger charges one call per requested valid position,
including repeats. It describes fixed traces and does not model adaptive control.
-/

namespace Qatlib.Concepts.StringQuery.LetterOracle

open Qatlib.Concepts.HspRecovery.CyclicRecovery (addOracleEquiv)
open Qatlib.Concepts.TensorRegisters.RegisterModel.BinaryShift (permU permU_unitary permU_mulVec)

variable {A G I : Type*} {n m : ℕ}

/-- A word with a fixed alphabet and a finite position register. -/
abbrev Word (A : Type*) (n : ℕ) := Fin n → A

/-- Read a valid position and return no letter at an address outside the word. -/
def readAt (w : Word A n) (i : ℕ) : Option A :=
  if h : i < n then some (w ⟨i, h⟩) else none

/-- Every valid natural address reads the corresponding letter. -/
@[simp] theorem read_at_valid (w : Word A n) (i : Fin n) : readAt w i = some (w i) := by
  simp [readAt, i.isLt]

/-- Right padding, including every address of an empty word, returns no letter. -/
@[simp] theorem read_at_invalid (w : Word A n) {i : ℕ} (h : n ≤ i) :
    readAt w i = none := by
  simp [readAt, Nat.not_lt.mpr h]

/-- An offset is added on each address fibre and subtracted by the inverse permutation. -/
def queryPermutation [AddGroup G] (offset : I → G) : Equiv.Perm (I × G) :=
  addOracleEquiv offset

/-- The coherent query operator extends the basis permutation linearly. -/
noncomputable def queryMatrix [AddGroup G] [Fintype G] [DecidableEq G]
    [Fintype I] [DecidableEq I] (offset : I → G) : Matrix (I × G) (I × G) ℂ :=
  permU (queryPermutation offset)

/-- Adding the encoded letter on each address fibre yields a unitary operator. -/
theorem query_matrix_unitary [AddGroup G] [Fintype G] [DecidableEq G]
    [Fintype I] [DecidableEq I] (offset : I → G) :
    queryMatrix offset ∈ Matrix.unitaryGroup (I × G) ℂ :=
  permU_unitary _

/-- The amplitude at an output address comes from the same input address with the offset undone. -/
theorem query_matrix_mul_vec [AddGroup G] [Fintype G] [DecidableEq G]
    [Fintype I] [DecidableEq I] (offset : I → G) (ψ : I × G → ℂ) (i : I) (y : G) :
    (queryMatrix offset).mulVec ψ (i, y) = ψ (i, y - offset i) :=
  congrFun (permU_mulVec (queryPermutation offset) ψ) (i, y)

/-- The letter oracle on a padded register adds zero when the address lies outside the word. -/
def paddedOffset [Zero G] (encode : A → G) (w : Word A n) (i : Fin m) : G :=
  ((readAt w i).map encode).getD 0

/-- In range, a padded query adds the same offset as the unpadded letter oracle. -/
theorem padded_offset_valid [Zero G] (encode : A → G) (w : Word A n)
    (i : Fin m) (h : (i : ℕ) < n) : paddedOffset encode w i = encode (w ⟨i, h⟩) := by
  simp [paddedOffset, readAt, h]

/-- A padded query leaves the whole basis state fixed at an invalid address. -/
theorem padded_query_invalid [AddGroup G] (encode : A → G) (w : Word A n)
    (i : Fin m) (h : n ≤ (i : ℕ)) (y : G) :
    queryPermutation (paddedOffset encode w) (i, y) = (i, y) := by
  simp [queryPermutation, paddedOffset, read_at_invalid w h]

/-- Reindexing addresses after querying a reindexed word equals querying after reindexing. -/
theorem query_reindex [AddGroup G] (e : Equiv.Perm I) (offset : I → G) (x : I × G) :
    e.prodCongr (Equiv.refl G) (queryPermutation (offset ∘ e) x) =
      queryPermutation offset (e.prodCongr (Equiv.refl G) x) :=
  rfl

/-- Rotate positions by repeatedly applying the cyclic successor, with the empty permutation
as the unique action on an empty word. -/
def rotateIndex (n k : ℕ) : Equiv.Perm (Fin n) :=
  (finRotate n) ^ k

/-- The rotated word reads the original word at the cyclically advanced position. -/
def rotateWord (k : ℕ) (w : Word A n) : Word A n :=
  w ∘ rotateIndex n k

/-- Cyclic translation intertwines the shifted and original coherent query on every amplitude. -/
theorem query_rotate_mul_vec [AddGroup G] [Fintype G] [DecidableEq G]
    (encode : A → G) (w : Word A n) (k : ℕ) (ψ : Fin n × G → ℂ)
    (i : Fin n) (y : G) :
    (queryMatrix (encode ∘ rotateWord k w)).mulVec
        (ψ ∘ (rotateIndex n k).prodCongr (Equiv.refl G)) (i, y) =
      (queryMatrix (encode ∘ w)).mulVec ψ (rotateIndex n k i, y) := by
  rw [query_matrix_mul_vec, query_matrix_mul_vec]
  rfl

/-- A classical batch of requested valid positions returns its letters in order. -/
def answers (w : Word A n) (positions : List (Fin n)) : List A :=
  positions.map w

/-- The classical query ledger counts invocations, including duplicate addresses. -/
def queryCount (positions : List (Fin n)) : ℕ :=
  positions.length

/-- Running two batches concatenates their transcripts and adds their query charges. -/
theorem answers_append (w : Word A n) (p q : List (Fin n)) :
    answers w (p ++ q) = answers w p ++ answers w q ∧
      queryCount (p ++ q) = queryCount p + queryCount q := by
  simp [answers, queryCount]

/-- Rotating a word is equivalent to rotating every address in the batch, at the same cost. -/
theorem answers_rotate (k : ℕ) (w : Word A n) (p : List (Fin n)) :
    answers (rotateWord k w) p = answers w (p.map (rotateIndex n k)) ∧
      queryCount (p.map (rotateIndex n k)) = queryCount p := by
  simp [answers, rotateWord, queryCount]

/-- The existence target asserts that some valid position satisfies the predicate. -/
def HasMatch (w : Word A n) (p : Fin n → A → Prop) : Prop :=
  ∃ i, p i (w i)

/-- A successful position result supplies a witness, and the absent result certifies
that no valid position satisfies the predicate. -/
def ValidPosition (w : Word A n) (p : Fin n → A → Prop) (r : Option (Fin n)) : Prop :=
  match r with
  | some i => p i (w i)
  | none => ¬ HasMatch w p

/-- A correct position result induces the correct Boolean existence result. -/
theorem valid_position_is_some_iff (w : Word A n) (p : Fin n → A → Prop)
    {r : Option (Fin n)} (h : ValidPosition w p r) :
    r.isSome = true ↔ HasMatch w p := by
  cases r with
  | none => simpa [ValidPosition] using h
  | some i =>
    simp only [ValidPosition] at h
    simp [HasMatch, show ∃ j, p j (w j) from ⟨i, h⟩]

/-- A position result for a rotated word transports to the original word when the predicate
uses the same translated coordinates. -/
theorem valid_position_rotate_iff (k : ℕ) (w : Word A n) (p : Fin n → A → Prop)
    (r : Option (Fin n)) :
    ValidPosition (rotateWord k w) (fun i a => p (rotateIndex n k i) a) r ↔
      ValidPosition w p (r.map (rotateIndex n k)) := by
  cases r with
  | some i => rfl
  | none =>
    change (¬ ∃ i, p (rotateIndex n k i) (w (rotateIndex n k i))) ↔
      ¬ ∃ i, p i (w i)
    constructor
    · intro h ⟨i, hi⟩
      apply h
      refine ⟨(rotateIndex n k).symm i, ?_⟩
      simpa only [Equiv.apply_symm_apply] using hi
    · intro h ⟨i, hi⟩
      exact h ⟨rotateIndex n k i, hi⟩

end Qatlib.Concepts.StringQuery.LetterOracle
