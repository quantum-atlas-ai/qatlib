/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Set
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Encoded qudit mixer blocks

A computational-basis encoding splits the physical labels into codewords and unused labels.
Exponentiation and successive multiplication act independently in these two blocks. This
gives a compression identity for one-hot and binary embeddings, and for any decomposition
of a physical mixer into such blocks. The identity does not infer transition amplitudes
from classical connectivity.
-/

@[expose] public section

namespace Qatlib.Concepts.AltOperator

open Matrix
open scoped Classical Matrix.Norms.Operator

universe u

/-- A one-hot basis word with its sole occupied position at `i`. -/
def oneHotWord {d : ℕ} (i : Fin d) : Fin d → Bool := fun j => decide (j = i)

/-- Distinct qudit labels have distinct one-hot words. -/
def oneHotEncoding (d : ℕ) : Fin d ↪ (Fin d → Bool) where
  toFun := oneHotWord
  inj' := by
    intro i j h
    have hi := congrFun h i
    simpa [oneHotWord] using hi.symm

/-- The first `d` words in a register with `2^n` binary labels. -/
def binaryEncoding (d n : ℕ) (h : d ≤ 2 ^ n) : Fin d ↪ Fin (2 ^ n) where
  toFun := Fin.castLE h
  inj' := by
    intro i j hij
    exact Fin.ext (congrArg (fun a : Fin (2 ^ n) => a.val) hij)

/-- The labels outside an injective computational-basis encoding. -/
abbrev OffCode {D B : Type u} (e : D ↪ B) := {b : B // b ∉ Set.range e}

/-- The false fiber contains unused labels and the true fiber contains logical labels. -/
abbrev CodeSector {D B : Type u} (e : D ↪ B) (flag : Bool) :=
  bif flag then D else OffCode e

/-- Identify the two disjoint label sectors with the full physical register. -/
noncomputable def encodingBasis {D B : Type u} (e : D ↪ B) :
    (Σ flag : Bool, CodeSector e flag) ≃ B :=
  (Equiv.sumEquivSigmaBool (OffCode e) D).symm.trans <|
    (Equiv.sumCongr (Equiv.refl (OffCode e)) (Equiv.ofInjective e e.injective)).trans <|
      (Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (Set.range e))

/-- Matrix blocks on the valid and unused sectors, written in physical coordinates. -/
noncomputable def codeBlock {D B : Type u} (e : D ↪ B)
    (A : Matrix D D ℂ) (C : Matrix (OffCode e) (OffCode e) ℂ) : Matrix B B ℂ :=
  Matrix.reindex (encodingBasis e) (encodingBasis e) <|
    Matrix.blockDiagonal' (fun b => match b with | false => C | true => A)

/-- Compression onto two codewords reads the logical block. -/
theorem code_block_codeword {D B : Type u} (e : D ↪ B)
    (A : Matrix D D ℂ) (C : Matrix (OffCode e) (OffCode e) ℂ) (i j : D) :
    codeBlock e A C (e i) (e j) = A i j := by
  have he (k : D) : (encodingBasis e).symm (e k) = ⟨true, k⟩ :=
    (encodingBasis e).symm_apply_eq.mpr rfl
  rw [codeBlock, Matrix.reindex_apply, Matrix.submatrix_apply, he, he]
  exact Matrix.blockDiagonal'_apply_eq _ _ _ _

/-- A codeword has zero transition matrix element into the unused sector. -/
theorem code_block_off_codeword {D B : Type u} (e : D ↪ B)
    (A : Matrix D D ℂ) (C : Matrix (OffCode e) (OffCode e) ℂ) (b : OffCode e) (i : D) :
    codeBlock e A C b (e i) = 0 := by
  have hb : (encodingBasis e).symm b = ⟨false, b⟩ :=
    (encodingBasis e).symm_apply_eq.mpr rfl
  have hi : (encodingBasis e).symm (e i) = ⟨true, i⟩ :=
    (encodingBasis e).symm_apply_eq.mpr rfl
  rw [codeBlock, Matrix.reindex_apply, Matrix.submatrix_apply, hb, hi]
  exact Matrix.blockDiagonal'_apply_ne _ _ _ (by decide)

/-- Exponentiation preserves code and unused blocks, including their exact matrix entries. -/
theorem code_block_exp {D B : Type u} [Fintype D] [Fintype B]
    [DecidableEq D] [DecidableEq B] (e : D ↪ B)
    (A : Matrix D D ℂ) (C : Matrix (OffCode e) (OffCode e) ℂ) :
    NormedSpace.exp (codeBlock e A C) = codeBlock e (NormedSpace.exp A) (NormedSpace.exp C) := by
  let _ : ∀ b : Bool, Fintype (CodeSector e b) := fun b => by
    cases b
    · exact inferInstanceAs (Fintype (OffCode e))
    · exact inferInstanceAs (Fintype D)
  let _ : ∀ b : Bool, DecidableEq (CodeSector e b) := fun b => by
    cases b
    · exact inferInstanceAs (DecidableEq (OffCode e))
    · exact inferInstanceAs (DecidableEq D)
  let M : ∀ b : Bool, Matrix (CodeSector e b) (CodeSector e b) ℂ :=
    fun b => match b with | false => C | true => A
  let E := Matrix.reindexAlgEquiv ℂ ℂ (encodingBasis e)
  change NormedSpace.exp (E (Matrix.blockDiagonal' M)) = E (Matrix.blockDiagonal' _)
  let : NormedAlgebra ℚ (Matrix (Σ b : Bool, CodeSector e b) (Σ b : Bool, CodeSector e b) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have he := NormedSpace.map_exp E E.toLinearMap.continuous_of_finiteDimensional
    (Matrix.blockDiagonal' M)
  refine he.symm.trans (congrArg E ((Matrix.exp_blockDiagonal' M).trans ?_))
  congr 1
  funext b
  refine (Pi.coe_exp M b).trans ?_
  cases b <;> rfl

/-- Composing two block mixers multiplies the logical and unused blocks separately. -/
theorem code_block_mul {D B : Type u} [Fintype D] [Fintype B]
    [DecidableEq B] (e : D ↪ B) (A₁ A₂ : Matrix D D ℂ)
    (C₁ C₂ : Matrix (OffCode e) (OffCode e) ℂ) :
    codeBlock e A₁ C₁ * codeBlock e A₂ C₂ = codeBlock e (A₁ * A₂) (C₁ * C₂) := by
  let _ : ∀ b : Bool, Fintype (CodeSector e b) := fun b => by
    cases b
    · exact inferInstanceAs (Fintype (OffCode e))
    · exact inferInstanceAs (Fintype D)
  let E := Matrix.reindexAlgEquiv ℂ ℂ (encodingBasis e)
  change E (Matrix.blockDiagonal' _) * E (Matrix.blockDiagonal' _) = E (Matrix.blockDiagonal' _)
  rw [← map_mul, ← Matrix.blockDiagonal'_mul]
  congr 2
  funext b
  cases b <;> rfl

end Qatlib.Concepts.AltOperator
