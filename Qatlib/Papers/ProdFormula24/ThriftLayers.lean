/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.OfFn

/-! # THRIFT evolution words and their two-colour layer schedules

In Eqs. (8) and (13) of arXiv:2403.08729v3, the free evolution cancels against
the inverse at the start of the first interaction factor. In the two-colour
Ising partition of Appendix C.2.1, a coupled even or odd evolution counts as a
two-qubit layer, while the free evolution consists of single-qubit gates.
The operators below belong to one fixed group, e.g. the system's unitary group.
-/

@[expose] public section
namespace Qatlib.Papers.ProdFormula24.ThriftLayers

variable {G : Type*} [Group G]

/-- Emit the leading free evolution followed by the inverse/free-plus-partition
pairs of Eq. (8), in matrix-product order. -/
def firstWord (free : G) (coupled : List G) : List G :=
  free :: coupled.flatMap (fun v => [free⁻¹, v])

/-- The emitted operators implement Eq. (8), for every ordered partition. -/
theorem first_product (free : G) (coupled : List G) :
    (firstWord free coupled).prod = free * (coupled.map (fun v => free⁻¹ * v)).prod := by
  have h (ws : List G) :
      (ws.flatMap (fun v => [free⁻¹, v])).prod = (ws.map (fun v => free⁻¹ * v)).prod := by
    induction ws with
    | nil => simp
    | cons v vs ih => simp [ih, mul_assoc]
  simp [firstWord, h]

/-- The two-colour first-order word has only one inverse-free layer between its two colours. -/
theorem two_color_product (f a b : G) : (firstWord f [a,b]).prod = a * f⁻¹ * b := by
  simp [firstWord, mul_assoc]

/-- Stages in the second-order two-colour circuit. The exponent two represents
two adjoining evolutions of the same time-independent block fused into one layer. -/
inductive Layer where
  | evenHalf | evenFull | oddFull | freeInverse
  deriving DecidableEq

/-- Interpret each stage, with a and b the half-step coupled evolutions. -/
def matrixOf (a b f : G) : Layer → G
  | .evenHalf => a
  | .evenFull => a ^ 2
  | .oddFull => b ^ 2
  | .freeInverse => f⁻¹

/-- Interior of a symmetric step, with the two odd half-layers fused. -/
def interior : List Layer := [.freeInverse, .oddFull, .freeInverse]

/-- At boundaries between steps the two even half-layers also fuse. -/
def middle : ℕ → List Layer
  | 0 => interior
  | k+1 => middle k ++ [.evenFull] ++ interior

/-- Second-order schedule for k+1 steps, retaining both endpoint half-layers. -/
def symmetricWord (k : ℕ) : List Layer := [.evenHalf] ++ middle k ++ [.evenHalf]

/-- A step times its adjoint at negative time implements the symmetric half-step
composition of Eq. (13). Time reversal inverts each primitive. -/
theorem symmetric_step (a b f : G) :
    (firstWord f [a,b]).prod * ((firstWord f⁻¹ [a⁻¹,b⁻¹]).prod)⁻¹ =
      a * (f⁻¹ * b ^ 2 * f⁻¹) * a := by
  simp [two_color_product, pow_two, mul_assoc]

/-- The complete fused schedule implements exactly the required power. -/
theorem symmetric_product (a b f : G) (k : ℕ) :
    ((symmetricWord k).map (matrixOf a b f)).prod =
      ((firstWord f [a,b]).prod * ((firstWord f⁻¹ [a⁻¹,b⁻¹]).prod)⁻¹) ^ (k+1) := by
  rw [symmetric_step]
  induction k with
  | zero => simp [symmetricWord, middle, interior, matrixOf, mul_assoc]
  | succ k ih =>
    simp only [symmetricWord, List.map_append, List.prod_append] at ih ⊢
    rw [pow_succ _ (k+1), ← ih]
    simp [middle, interior, matrixOf, pow_two, mul_assoc]

/-- Ignore the single-qubit free evolution when counting arbitrary two-qubit layers. -/
def twoQubitCost : Layer → ℕ
  | .freeInverse => 0
  | _ => 1

/-- Table 1's THRIFT 2 circuit requires 2N+1 two-qubit layers for positive N. -/
theorem symmetric_depth (k : ℕ) :
    ((symmetricWord k).map twoQubitCost).sum = 2 * (k+1) + 1 := by
  have h (m : ℕ) : ((middle m).map twoQubitCost).sum = 2 * m + 1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp [middle, interior, twoQubitCost, ih]
      omega
  simp [symmetricWord, twoQubitCost, h]
  omega

end Qatlib.Papers.ProdFormula24.ThriftLayers
