/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.List.Count
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Queries in the recursively expanded double-bracket circuit

[GroundDBrak24], Eqs. (17), (22), (23), and (25), substitute
`U† exp(i t H₀) U` for a current-Hamiltonian evolution. The word
below records the signed physical Hamiltonian evolutions, the warm-start
unitary and its adjoint. Occurrence counts refer to the printed recursive
construction before optional pulse fusion.
-/

namespace Qatlib.Papers.GroundDBrak24.MainResults.FoldedQueries

/-- The three kinds of primitive occurrence in the unfolded product. -/
inductive Kind where
  | warm
  | diagonal
  | hamiltonian
  deriving DecidableEq

/-- Primitive warm-start and signed evolution operators. -/
inductive Gate (t : Type) where
  | warm (adjoint : Bool)
  | diagonal (time : t)
  | hamiltonian (time : t)

/-- The kind of query does not depend on pulse time or direction. -/
def Gate.kind {t : Type} : Gate t → Kind
  | .warm _ => .warm
  | .diagonal _ => .diagonal
  | .hamiltonian _ => .hamiltonian

/-- The adjoint reverses a warm start or negates the corresponding evolution time. -/
def Gate.adj {t : Type} [Neg t] : Gate t → Gate t
  | .warm inverse => .warm (!inverse)
  | .diagonal time => .diagonal (-time)
  | .hamiltonian time => .hamiltonian (-time)

/-- The adjoint of a matrix product has the reversed adjoint factors. -/
def adjointWord {t : Type} [Neg t] (word : List (Gate t)) : List (Gate t) :=
  word.reverse.map Gate.adj

/-- Count the primitive occurrences of one chosen kind. -/
def count {t : Type} (k : Kind) (word : List (Gate t)) : ℕ :=
  word.countP fun gate => decide (gate.kind = k)

/-- Counts add when two actual product words are concatenated. -/
@[simp] theorem count_append {t : Type} (k : Kind) (a b : List (Gate t)) :
    count k (a ++ b) = count k a + count k b := by
  simp [count]

/-- The adjoint word contains the same number of occurrences of every kind. -/
@[simp] theorem count_adjoint {t : Type} [Neg t] (k : Kind) (word : List (Gate t)) :
    count k (adjointWord word) = count k word := by
  have kind_adj (gate : Gate t) : gate.adj.kind = gate.kind := by cases gate <;> rfl
  simp [count, adjointWord, Function.comp_def, kind_adj]

/-- Factors in a formula written using the diagonal generator and current Hamiltonian. -/
inductive Factor (t : Type) where
  | diagonal (time : t)
  | current (time : t)

/-- The number of current-Hamiltonian evolutions per product-formula step. -/
def formulaCalls {t : Type} (factors : List (Factor t)) : ℕ :=
  factors.countP fun factor => match factor with
    | .diagonal _ => false
    | .current _ => true

/-- Substitute the actual conjugated input-Hamiltonian evolution in a formula factor. -/
def expandFactor {t : Type} [Neg t] (word : List (Gate t)) : Factor t → List (Gate t)
  | .diagonal time => [.diagonal time]
  | .current time => adjointWord word ++ [.hamiltonian time] ++ word

/-- The recursively unfolded product starts with one copy of the preceding warm word. -/
def expandStep {t : Type} [Neg t] (factors : List (Factor t))
    (word : List (Gate t)) : List (Gate t) :=
  word ++ factors.flatMap (expandFactor word)

/-- The level-zero product is the original warm start. -/
def unfolded {t : Type} [Neg t] (factors : List (Factor t)) : ℕ → List (Gate t)
  | 0 => [.warm false]
  | k + 1 => expandStep factors (unfolded factors k)

/-- Each current-Hamiltonian slot inserts two copies of the preceding warm-start calls. -/
theorem expanded_warm {t : Type} [Neg t] (word : List (Gate t)) (factors : List (Factor t)) :
    count .warm (factors.flatMap (expandFactor word)) =
      2 * count .warm word * formulaCalls factors := by
  induction factors with
  | nil => simp [count, formulaCalls]
  | cons factor rest ih =>
      rw [List.flatMap_cons, count_append, ih]
      cases factor with
      | diagonal time => simp [expandFactor, count, Gate.kind, formulaCalls]
      | current time =>
          rw [expandFactor, count_append, count_append, count_adjoint]
          simp [count, Gate.kind, formulaCalls]
          ring

/-- Each current-Hamiltonian slot inserts one new input evolution as well as two old words. -/
theorem expanded_hamiltonian {t : Type} [Neg t] (word : List (Gate t))
    (factors : List (Factor t)) :
    count .hamiltonian (factors.flatMap (expandFactor word)) =
      (2 * count .hamiltonian word + 1) * formulaCalls factors := by
  induction factors with
  | nil => simp [count, formulaCalls]
  | cons factor rest ih =>
      rw [List.flatMap_cons, count_append, ih]
      cases factor with
      | diagonal time => simp [expandFactor, count, Gate.kind, formulaCalls]
      | current time =>
          rw [expandFactor, count_append, count_append, count_adjoint]
          simp [count, Gate.kind, formulaCalls]
          ring

/-- The warm-start query count has the power law from the explicit recursive substitution. -/
theorem warm_power {t : Type} [Neg t] (factors : List (Factor t)) (k : ℕ) :
    count .warm (unfolded factors k) = (2 * formulaCalls factors + 1) ^ k := by
  induction k with
  | zero => simp [unfolded, count, Gate.kind]
  | succ k ih =>
      rw [unfolded, expandStep, count_append, expanded_warm, ih, pow_succ]
      ring

/-- Twice the input-Hamiltonian query count plus one equals the same power. -/
theorem hamiltonian_power {t : Type} [Neg t] (factors : List (Factor t)) (k : ℕ) :
    2 * count .hamiltonian (unfolded factors k) + 1 = (2 * formulaCalls factors + 1) ^ k := by
  induction k with
  | zero => simp [unfolded, count, Gate.kind]
  | succ k ih =>
      rw [unfolded, expandStep, count_append, expanded_hamiltonian, pow_succ, ← ih]
      ring

/-- Interpret every physical factor as a unitary or, more generally, an element of a group. -/
def Gate.evaluate {t G : Type} [Group G] (warm : G) (diagonal hamiltonian : t → G) :
    Gate t → G
  | .warm false => warm
  | .warm true => warm⁻¹
  | .diagonal time => diagonal time
  | .hamiltonian time => hamiltonian time

/-- Reversing and adjoining the factors gives the inverse of the interpreted word. -/
theorem eval_adjoint {t G : Type} [Neg t] [Group G] (warm : G)
    (diagonal hamiltonian : t → G)
    (hd : ∀ time, diagonal (-time) = (diagonal time)⁻¹)
    (hh : ∀ time, hamiltonian (-time) = (hamiltonian time)⁻¹) (word : List (Gate t)) :
    ((adjointWord word).map (Gate.evaluate warm diagonal hamiltonian)).prod =
      ((word.map (Gate.evaluate warm diagonal hamiltonian)).prod)⁻¹ := by
  have adj (gate : Gate t) :
      Gate.evaluate warm diagonal hamiltonian gate.adj =
        (Gate.evaluate warm diagonal hamiltonian gate)⁻¹ := by
    cases gate with
    | warm inverse => cases inverse <;> simp [Gate.adj, Gate.evaluate]
    | diagonal time => exact hd time
    | hamiltonian time => exact hh time
  simp [adjointWord, List.prod_inv_reverse, List.map_map, List.map_reverse,
    Function.comp_def, adj]

/-- The current-Hamiltonian case is the conjugated physical evolution in the source. -/
theorem eval_current {t G : Type} [Neg t] [Group G] (warm : G)
    (diagonal hamiltonian : t → G)
    (hd : ∀ time, diagonal (-time) = (diagonal time)⁻¹)
    (hh : ∀ time, hamiltonian (-time) = (hamiltonian time)⁻¹)
    (word : List (Gate t)) (time : t) :
    ((expandFactor word (.current time)).map (Gate.evaluate warm diagonal hamiltonian)).prod =
      ((word.map (Gate.evaluate warm diagonal hamiltonian)).prod)⁻¹ * hamiltonian time *
        (word.map (Gate.evaluate warm diagonal hamiltonian)).prod := by
  simp [expandFactor, eval_adjoint warm diagonal hamiltonian hd hh, Gate.evaluate, mul_assoc]

/-- The first-order product from Eq. (17), in printed product order. -/
def firstOrder {t : Type} [Neg t] (r : t) : List (Factor t) :=
  [.diagonal r, .current r, .diagonal (-r)]

/-- Eqs. (22) and (23) count four input-Hamiltonian and nine warm-start occurrences at level two. -/
theorem two_steps_queries {t : Type} [Neg t] (r : t) :
    count .hamiltonian (unfolded (firstOrder r) 2) = 4 ∧
      count .warm (unfolded (firstOrder r) 2) = 9 := by
  have countOne : formulaCalls (firstOrder r) = 1 := rfl
  constructor
  · have h := hamiltonian_power (firstOrder r) 2
    rw [countOne] at h
    omega
  · rw [warm_power, countOne]
    decide

/-- The five factors in the higher-order product of Eq. (25). -/
def higherOrder (r phi : ℝ) : List (Factor ℝ) :=
  [.diagonal (r * phi), .current r, .diagonal (-(r * (phi + 1))),
    .current (-(r * (1 - phi))), .diagonal r]

/-- Eq. (25) uses two current-Hamiltonian factors and yields (5^k) warm-start calls. -/
theorem higher_order_queries (r phi : ℝ) (k : ℕ) :
    count .warm (unfolded (higherOrder r phi) k) = 5 ^ k ∧
      2 * count .hamiltonian (unfolded (higherOrder r phi) k) + 1 = 5 ^ k := by
  have calls : formulaCalls (higherOrder r phi) = 2 := rfl
  exact ⟨by rw [warm_power, calls], by rw [hamiltonian_power, calls]⟩

/-- The actual second unfolded product printed in Eq. (23), with diagonal pulses fused. -/
def secondPrinted (r : ℝ) : List (Gate ℝ) :=
  [.warm false, .diagonal r, .warm true, .hamiltonian r,
   .warm false, .diagonal r, .warm true, .hamiltonian (-r),
   .warm false, .diagonal (-r), .warm true, .hamiltonian r,
   .warm false, .diagonal r, .warm true, .hamiltonian r,
   .warm false, .diagonal (-(r + r))]

/-- The printed fusion preserves the physical product for one-parameter diagonal dynamics. -/
theorem eval_second_printed {G : Type} [Group G] (r : ℝ) (warm : G)
    (diagonal hamiltonian : ℝ → G)
    (hd : ∀ time, diagonal (-time) = (diagonal time)⁻¹)
    (hadd : ∀ a b, diagonal (a + b) = diagonal a * diagonal b) :
    ((unfolded (firstOrder r) 2).map (Gate.evaluate warm diagonal hamiltonian)).prod =
      ((secondPrinted r).map (Gate.evaluate warm diagonal hamiltonian)).prod := by
  have tail : diagonal (-r + -r) = (diagonal r)⁻¹ * (diagonal r)⁻¹ := by
    simpa only [hd r] using hadd (-r) (-r)
  simp [unfolded, firstOrder, expandStep, expandFactor, adjointWord, Gate.adj,
    Gate.evaluate, secondPrinted, hd r, tail]

/-- Eq. (23) has exactly nine warm-start, four input, and five fused diagonal occurrences. -/
theorem second_printed_counts (r : ℝ) :
    count .warm (secondPrinted r) = 9 ∧ count .hamiltonian (secondPrinted r) = 4 ∧
      count .diagonal (secondPrinted r) = 5 := by
  exact ⟨rfl, rfl, rfl⟩

end Qatlib.Papers.GroundDBrak24.MainResults.FoldedQueries
