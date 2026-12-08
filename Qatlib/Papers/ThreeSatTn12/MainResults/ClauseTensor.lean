/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Boolean copy tensors and clause penalties for 3SAT

The copy tensor fixes each internal Boolean wire to its addressed variable. With the
allowed-word clause tensor, the contraction has coefficient one on satisfying
assignments and zero elsewhere. The diagonal rejected-word penalties commute.
Their common zero space contains a nonzero vector exactly for satisfiable instances.
This module gives finite identities without a complexity bound for contracting the network.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.ThreeSatTn12.MainResults

/-- A three-port Boolean tensor index, or an assignment to the three variables in one clause. -/
abbrev Triple := Fin 3 → Bool

/-- Equation (7) as printed, with unit weight on the word rejected in equation (5). -/
noncomputable def printedClause (rejected input : Triple) : ℕ := by
  classical
  exact if input = rejected then 1 else 0

/-- The clause tensor described on page 5, with unit weight exactly on allowed words. -/
noncomputable def allowedClause (rejected input : Triple) : ℕ := by
  classical
  exact if input = rejected then 0 else 1

/-- Product of the copy-tensor constraints in equation (6), viewed across all ports. -/
noncomputable def copyWeight {C V : Type} (address : C → Fin 3 → V)
    (assignment : V → Bool) (wires : C → Triple) : ℕ := by
  classical
  exact if wires = fun c j => assignment (address c j) then 1 else 0

/-- Distinct ports have independent Boolean wires before the copy constraints are applied. -/
noncomputable def tensorCoefficient {C V : Type} [Fintype C]
    (address : C → Fin 3 → V) (rejected : C → Triple) (clauseTensor : Triple → Triple → ℕ)
    (assignment : V → Bool) : ℕ := by
  classical
  exact ∑ wires : C → Triple,
    copyWeight address assignment wires * ∏ c, clauseTensor (rejected c) (wires c)

/-- Each copy constraint fixes its own wire to the physical variable at its address. -/
theorem copy_weight_eq_product {C V : Type} [Fintype C]
    (address : C → Fin 3 → V) (assignment : V → Bool) (wires : C → Triple) :
    copyWeight address assignment wires =
      ∏ c, ∏ j : Fin 3, if wires c j = assignment (address c j) then 1 else 0 := by
  classical
  by_cases hw : wires = fun c j => assignment (address c j)
  · subst wires
    simp [copyWeight]
  · have he : ∃ c j, wires c j ≠ assignment (address c j) := by
      by_contra hn
      apply hw
      funext c j
      by_contra h
      exact hn ⟨c, j, h⟩
    obtain ⟨c, j, hj⟩ := he
    have hf : (∏ k : Fin 3, if wires c k = assignment (address c k) then 1 else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
    simp only [copyWeight, ite_eq_right hw]
    exact (Finset.prod_eq_zero (Finset.mem_univ c) hf).symm

/-- The finite sum of all internal wire settings reduces to the one which agrees with the input. -/
theorem coefficient_eq_product {C V : Type} [Fintype C]
    (address : C → Fin 3 → V) (rejected : C → Triple) (clauseTensor : Triple → Triple → ℕ)
    (assignment : V → Bool) :
    tensorCoefficient address rejected clauseTensor assignment =
      ∏ c, clauseTensor (rejected c) (fun j => assignment (address c j)) := by
  classical
  simp [tensorCoefficient, copyWeight, ite_mul]

/-- Every addressed triple differs from its clause's rejected word. -/
def Satisfies {C V : Type} (address : C → Fin 3 → V) (rejected : C → Triple)
    (assignment : V → Bool) : Prop :=
  ∀ c, (fun j => assignment (address c j)) ≠ rejected c

/-- The Boolean satisfaction predicate as a zero-or-one amplitude. -/
noncomputable def solutionIndicator {C V : Type} (address : C → Fin 3 → V)
    (rejected : C → Triple) (assignment : V → Bool) : ℕ := by
  classical
  exact if Satisfies address rejected assignment then 1 else 0

/-- The contraction with the page-5 clause tensor is the actual solution indicator. -/
theorem corrected_coefficient {C V : Type} [Fintype C]
    (address : C → Fin 3 → V) (rejected : C → Triple) (assignment : V → Bool) :
    tensorCoefficient address rejected allowedClause assignment =
      solutionIndicator address rejected assignment := by
  classical
  rw [coefficient_eq_product]
  by_cases h : Satisfies address rejected assignment
  · have hc (c : C) := h c
    simp [h, allowedClause, hc, solutionIndicator]
  · have he : ∃ c, (fun j => assignment (address c j)) = rejected c := by
      by_contra hn
      exact h (fun c hc => hn ⟨c, hc⟩)
    obtain ⟨c, hc⟩ := he
    simp only [solutionIndicator, ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [allowedClause, hc])

/-- The count of physical assignments satisfying all clauses. -/
noncomputable def satisfyingCount {C V : Type} [Fintype (V → Bool)]
    (address : C → Fin 3 → V) (rejected : C → Triple) : ℕ := by
  classical
  exact (Finset.univ.filter (Satisfies address rejected)).card

/-- The exact squared norm and all-ones overlap both give the integer counting reduction. -/
theorem corrected_contractions {C V : Type} [Fintype C] [Fintype (V → Bool)]
    (address : C → Fin 3 → V) (rejected : C → Triple) :
    (∑ x : V → Bool, tensorCoefficient address rejected allowedClause x ^ 2) =
        satisfyingCount address rejected ∧
      (∑ x : V → Bool, tensorCoefficient address rejected allowedClause x) =
        satisfyingCount address rejected := by
  classical
  have hSquare (x : V → Bool) : solutionIndicator address rejected x ^ 2 =
      solutionIndicator address rejected x := by
    by_cases hx : Satisfies address rejected x <;> simp [solutionIndicator, hx]
  have hSum : (∑ x : V → Bool, solutionIndicator address rejected x) =
      satisfyingCount address rejected := by
    simp only [solutionIndicator, satisfyingCount]
    rw [← Finset.sum_filter]
    simp
  simp only [corrected_coefficient, hSquare, hSum, and_self]

/-- The positive clause on three distinct variables rejects the all-false assignment. -/
noncomputable def singleClause (clauseTensor : Triple → Triple → ℕ) (assignment : Triple) : ℕ :=
  tensorCoefficient (fun (_ : Unit) j => j) (fun _ _ => false) clauseTensor assignment

/-- For the actual single-clause network, the printed and corrective squared norms are one and seven. -/
theorem printed_and_corrected_counts :
    (∑ x : Triple, singleClause printedClause x ^ 2) = 1 ∧
      (∑ x : Triple, singleClause allowedClause x ^ 2) = 7 := by
  classical
  constructor
  · simp [singleClause, coefficient_eq_product, printedClause, ite_pow]
  · have hc : Fintype.card Triple = 8 := by
      simp [Triple]
    let word : Triple := fun _ => false
    have ht (x : Triple) : singleClause allowedClause x ^ 2 =
        (if x ≠ word then 1 else 0) := by
      by_cases hx : x = word <;> simp [singleClause, coefficient_eq_product, allowedClause, word,
        hx]
    have hf : (Finset.univ.filter fun x : Triple => x ≠ word) = Finset.univ.erase word := by
      ext x
      simp
    rw [Finset.sum_congr rfl (fun x _ => ht x), ← Finset.sum_filter, hf]
    simp [Finset.card_erase_of_mem, hc]

/-- A clause projector on the three addressed bits, extended by identity on the other bits. -/
noncomputable def clausePenalty {V : Type} (address : Fin 3 → V)
    (rejected : Triple) (ψ : (V → Bool) → ℂ) : (V → Bool) → ℂ := by
  classical
  exact fun x => if (fun j => x (address j)) = rejected then ψ x else 0

/-- The three-variable instance of equation (5) keeps a single basis amplitude. -/
noncomputable def penalty (rejected : Triple) (ψ : Triple → ℂ) : Triple → ℂ :=
  clausePenalty id rejected ψ

/-- A nonzero common zero state exists precisely when the original clauses are satisfiable. -/
theorem satisfiable_iff_has_common_zero {C V : Type} (address : C → Fin 3 → V)
    (rejected : C → Triple) :
    (∃ x, Satisfies address rejected x) ↔
      ∃ ψ : (V → Bool) → ℂ, ψ ≠ 0 ∧ ∀ c, clausePenalty (address c) (rejected c) ψ = 0 := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    let ψ : (V → Bool) → ℂ := fun y => if y = x then 1 else 0
    refine ⟨ψ, ?_, ?_⟩
    · intro hzero
      have hAtX := congrFun hzero x
      simp [ψ] at hAtX
    · intro c
      funext y
      by_cases h : y = x
      · subst y
        simp [clausePenalty, hx c]
      · simp [clausePenalty, ψ, h]
  · rintro ⟨ψ, hψ, hzero⟩
    by_contra hn
    apply hψ
    funext x
    have hex : ∃ c, (fun j => x (address c j)) = rejected c := by
      by_contra h
      exact hn ⟨x, fun c hc => h ⟨c, hc⟩⟩
    obtain ⟨c, hc⟩ := hex
    simpa [clausePenalty, hc] using congrFun (hzero c) x

/-- Each clause operator is idempotent, and all pairs of clause operators commute. -/
theorem penalty_idempotent_and_commutes (a b : Triple) (ψ : Triple → ℂ) :
    penalty a (penalty a ψ) = penalty a ψ ∧
      penalty a (penalty b ψ) = penalty b (penalty a ψ) := by
  classical
  constructor <;> funext x
  · by_cases h : x = a <;> simp [penalty, clausePenalty, h]
  · by_cases ha : x = a <;> by_cases hb : x = b <;> simp [penalty, clausePenalty, ha, hb]

/-- Taking the eight clauses on the same variables gives a total Hamiltonian equal to identity. -/
theorem all_penalties_sum (ψ : Triple → ℂ) :
    (fun x => ∑ a : Triple, penalty a ψ x) = ψ := by
  classical
  funext x
  simp [penalty, clausePenalty]

/-- The eight commuting clause projections have no nonzero common kernel vector. -/
theorem no_common_zero :
    ¬ ∃ ψ : Triple → ℂ, ψ ≠ 0 ∧ ∀ rejected, penalty rejected ψ = 0 := by
  rintro ⟨ψ, hψ, hzero⟩
  apply hψ
  funext x
  have hx := congrFun (hzero x) x
  simpa [penalty, clausePenalty] using hx

end Qatlib.Papers.ThreeSatTn12.MainResults
