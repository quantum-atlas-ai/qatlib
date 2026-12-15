/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Finset.Basic

@[expose] public section

/-!
# Minimum-cut input and internal response models

[ApersLee21], Section 2.3, uses a pair-addressed matrix weight response and a
degree-indexed neighbor-and-weight response. The coherent basis action preserves
the address, adds the vertex code, and XORs the weight code. The contraction
routine masks a response using the returned endpoints and a known partition.
-/

namespace Qatlib.Foundations.MincutOracles.QueryModels

/-- An encoded fixed-width weight. -/
abbrev WeightWord (width : ℕ) := Fin width → Bool

/-- XOR the source weight into a target weight register. -/
def xorWord {width : ℕ} (a b : WeightWord width) : WeightWord width := fun i => a i ^^ b i

/-- Two identical weight updates restore the weight register. -/
theorem xorWord_cancel {width : ℕ} (a b : WeightWord width) : xorWord (xorWord a b) b = a := by
  funext i
  change ((a i ^^ b i) ^^ b i) = a i
  cases a i <;> cases b i <;> rfl

/-- An adjacency-matrix response, on the addresses representing unordered vertex pairs. -/
def matrixBasis {Addr : Type*} {width : ℕ} (weight : Addr → WeightWord width) :
    (Addr × WeightWord width) ≃ (Addr × WeightWord width) where
  toFun x := (x.1, xorWord x.2 (weight x.1))
  invFun x := (x.1, xorWord x.2 (weight x.1))
  left_inv x := Prod.ext rfl (xorWord_cancel x.2 (weight x.1))
  right_inv x := Prod.ext rfl (xorWord_cancel x.2 (weight x.1))

/-- The degree response determines the legal addressed entries of a fixed neighbor array. -/
structure NeighborArray (V : Type*) (α : Type*) where
  degree : V → ℕ
  neighbor : (v : V) → Fin (degree v) → V
  weight : (v : V) → Fin (degree v) → α

/-- An adjacency-array input address consists of a vertex and a valid slot at that vertex. -/
abbrev NeighborArray.Address {V α : Type*} (A : NeighborArray V α) := Σ v, Fin (A.degree v)

/-- An adjacency-array answer contains both the identity and the weight of the neighbor. -/
def NeighborArray.answer {V α : Type*} (A : NeighborArray V α) (q : A.Address) : V × α :=
  (A.neighbor q.1 q.2, A.weight q.1 q.2)

/-- The array basis action adds the vertex code and XORs the weight code. The vertex
register group may be instantiated by the paper's additive group modulo the vertex count. -/
def NeighborArray.basis {V Code : Type*} [AddGroup Code] {width : ℕ}
    (A : NeighborArray V (WeightWord width)) (encode : V → Code) :
    (A.Address × Code × WeightWord width) ≃ (A.Address × Code × WeightWord width) where
  toFun x := (x.1, x.2.1 + encode (A.answer x.1).1, xorWord x.2.2 (A.answer x.1).2)
  invFun x := (x.1, x.2.1 - encode (A.answer x.1).1, xorWord x.2.2 (A.answer x.1).2)
  left_inv x := Prod.ext rfl (Prod.ext (add_sub_cancel_right x.2.1 (encode (A.answer x.1).1))
    (xorWord_cancel x.2.2 (A.answer x.1).2))
  right_inv x := Prod.ext rfl (Prod.ext (sub_add_cancel x.2.1 (encode (A.answer x.1).1))
    (xorWord_cancel x.2.2 (A.answer x.1).2))

/-- A known partition zeroes the weight of a within-block matrix response. -/
def maskedMatrix {V P α : Type*} [DecidableEq P] [Zero α]
    (tag : V → P) (w : V → V → α) (u v : V) : α :=
  if tag u = tag v then 0 else w u v

/-- One array response supplies the two endpoints and weight used by the same mask. -/
def NeighborArray.masked {V P α : Type*} [DecidableEq P] [Zero α]
    (A : NeighborArray V α) (tag : V → P) (q : A.Address) : α :=
  let answer := A.answer q
  if tag q.1 = tag answer.1 then 0 else answer.2

/-- If the input representations agree, the two internal cross-block responses agree
at each valid neighbor slot. -/
theorem NeighborArray.masked_eq_matrix {V P α : Type*} [DecidableEq P] [Zero α]
    (A : NeighborArray V α) (tag : V → P) (w : V → V → α)
    (h : ∀ q : A.Address, (A.answer q).2 = w q.1 (A.answer q).1) (q : A.Address) :
    A.masked tag q = maskedMatrix tag w q.1 (A.answer q).1 := by
  simp only [NeighborArray.masked, maskedMatrix, h q]

end Qatlib.Foundations.MincutOracles.QueryModels
