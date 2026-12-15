/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Signatures of a graph cut over GF(2)

For a finite simple graph `G` on `V`, a cut `X : Finset V`, and an assignment
`z : (V \ X) → ZMod 2`, the boundary signature is

`sigma_X(z) = A[X, V \ X] *ᵥ z`.

Its image has cardinality exactly `2 ^ rank(A[X, V \\ X])`, hence at most
`2 ^ rank(A[X, V \\ X])`.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000

open Matrix

namespace Qatlib.Concepts.CutRankDp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `X`-by-`V \ X` cut submatrix of the GF(2) adjacency matrix. -/
def cutMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Matrix X {v // v ∉ X} (ZMod 2) :=
  (G.adjMatrix (ZMod 2)).submatrix (fun x => x.1) (fun y => y.1)

/-- The linear signature map `z ↦ A[X, V \ X] *ᵥ z`. -/
def signatureMap (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    ({v // v ∉ X} → ZMod 2) →ₗ[ZMod 2] (X → ZMod 2) :=
  (cutMatrix G X).mulVecLin

/-- The signature of a boundary assignment `z` on `V \ X`. -/
def signature (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    (z : {v // v ∉ X} → ZMod 2) : X → ZMod 2 :=
  signatureMap G X z

/-- The image of the signature map, as a finite set. This is a computable
representative used for concrete `decide` checks; the general theorem below
uses the linear-map range. -/
noncomputable def signatureFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset (X → ZMod 2) :=
  Finset.univ.image (signature G X)

/-- For a matrix `M` over `ZMod 2`, the range of `M.mulVecLin` has cardinality
`2 ^ M.rank`. This is the linear-algebra core of the signature bound. -/
theorem natCard_range_mulVecLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι κ (ZMod 2)) :
    Nat.card (LinearMap.range M.mulVecLin) = 2 ^ M.rank := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ↥(LinearMap.range M.mulVecLin))]
  rw [Nat.card_eq_fintype_card, ZMod.card]
  rfl

/-- **Signature cardinality.** The signature map has exactly `2 ^ rank` values. -/
theorem signature_card (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Nat.card (LinearMap.range (signatureMap G X)) = 2 ^ (cutMatrix G X).rank := by
  simpa [signatureMap] using natCard_range_mulVecLin (M := cutMatrix G X)

/-- **Signature bound.** The number of signatures is at most `2 ^ cut-rank`. -/
theorem signature_card_le (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Nat.card (LinearMap.range (signatureMap G X)) ≤ 2 ^ (cutMatrix G X).rank :=
  le_of_eq (signature_card G X)

/-! ## Concrete `3 x 3` grid check -/

/-- The `3 x 3` grid on `Fin 9` (row-major numbering). -/
def grid3 : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel (fun u v : Fin 9 =>
    (u.val / 3 = v.val / 3 ∧ u.val + 1 = v.val) ∨
    (u.val % 3 = v.val % 3 ∧ u.val + 3 = v.val))

instance : DecidableRel grid3.Adj := by
  intro u v
  unfold grid3 SimpleGraph.fromRel
  infer_instance

/-- The first column of the `3 x 3` grid. -/
def X3 : Finset (Fin 9) := {0, 3, 6}

/-- The cut matrix of the first column is a `3 x 6` matrix, so its rank is at
most `3`. -/
theorem X3_rank_le_three : (cutMatrix grid3 X3).rank ≤ 3 := by
  have hcard : Fintype.card X3 = 3 := by decide
  simpa [hcard] using Matrix.rank_le_card_height (cutMatrix grid3 X3)

/-- Computable image of the signature map for the first-column cut: it has all
`2^3 = 8` possible signatures. -/
theorem X3_signatureFinset_card : (signatureFinset grid3 X3).card = 8 := by
  decide

/-- Concrete instance of the bound: the first-column cut has at most
`2^3 = 8` signatures. -/
theorem X3_signature_bound :
    Nat.card (LinearMap.range (signatureMap grid3 X3)) ≤ 8 := by
  have h := signature_card_le grid3 X3
  have hr := X3_rank_le_three
  calc
    Nat.card (LinearMap.range (signatureMap grid3 X3))
        ≤ 2 ^ (cutMatrix grid3 X3).rank := h
    _ ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hr
    _ = 8 := by norm_num

end Qatlib.Concepts.CutRankDp

namespace Qatlib.Concepts.CutRankDp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The full `X`-by-`V` matrix `A[X, V]`. -/
def fullCutMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Matrix X V (ZMod 2) :=
  (G.adjMatrix (ZMod 2)).submatrix (fun x => x.1) id

/-- The all-`V` signature map `z ↦ A[X, V] *ᵥ z`. -/
def fullSignatureMap (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (V → ZMod 2) →ₗ[ZMod 2] (X → ZMod 2) :=
  (fullCutMatrix G X).mulVecLin

/-- If `z` ranges over all of `V`, the image has cardinality
`2 ^ rank(A[X, V])`. -/
theorem fullSignature_card (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Nat.card (LinearMap.range (fullSignatureMap G X)) =
      2 ^ (fullCutMatrix G X).rank := by
  simpa [fullSignatureMap] using natCard_range_mulVecLin (M := fullCutMatrix G X)

/-- The intended cut matrix has rank at most the full `A[X, V]` rank. -/
theorem cutRank_le_fullRank (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (cutMatrix G X).rank ≤ (fullCutMatrix G X).rank := by
  simpa [cutMatrix, fullCutMatrix, Function.comp_def] using
    Matrix.rank_submatrix_le (fullCutMatrix G X) (fun x : X => x)
      (fun y : {v // v ∉ X} => y.1)

end Qatlib.Concepts.CutRankDp


namespace Qatlib.Concepts.CutRankDp

/-- The corner cut `{0}`. -/
def X1 : Finset (Fin 9) := {0}

/-- The corner-cut matrix has one row, so rank at most `1`. -/
theorem X1_rank_le_one : (cutMatrix grid3 X1).rank ≤ 1 := by
  have hcard : Fintype.card X1 = 1 := by decide
  simpa [hcard] using Matrix.rank_le_card_height (cutMatrix grid3 X1)

set_option maxRecDepth 10000

/-- The corner cut has both signature values. -/
theorem X1_signatureFinset_card : (signatureFinset grid3 X1).card = 2 := by
  decide

/-- Concrete corner-cut bound. -/
theorem X1_signature_bound :
    Nat.card (LinearMap.range (signatureMap grid3 X1)) ≤ 2 := by
  have h := signature_card_le grid3 X1
  have hr := X1_rank_le_one
  calc
    Nat.card (LinearMap.range (signatureMap grid3 X1))
        ≤ 2 ^ (cutMatrix grid3 X1).rank := h
    _ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hr
    _ = 2 := by norm_num

end Qatlib.Concepts.CutRankDp
