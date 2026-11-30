/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ExactSat15.MainResults.SearchComplexity
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Occupation clauses and the reduced-register marker

Source: arXiv:1512.00859v2, Section II, equations (1)–(6), and Section III,
equation (7). The incidence matrix uses one position per variable in each
clause. The same reduced register is used for verification, enumeration,
counting, and the unknown-count search law.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount
open Qatlib.Papers.ExactSat15.MainResults.XorReductionSubspace

namespace Qatlib.Papers.ExactSat15.MainResults

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {n m : ℕ}

/-- A row specifies absent variables by none and present variables by their negation flag. -/
abbrev OccupationClauses (m n : ℕ) := Fin m → Fin n → Option Bool

/-- The contribution of one variable to a clause's number of true literals. -/
def literalCount (sign : Option Bool) (x : ZMod 2) : ℕ :=
  match sign with
  | none => 0
  | some negated => if (x = 1) ≠ (negated = true) then 1 else 0

/-- Evaluate the original occupation formula, using the exact count in every clause. -/
def OccupationSatisfied (C : OccupationClauses m n) (q : ℕ) (x : Fin n → ZMod 2) : Prop :=
  ∀ a, (∑ i, literalCount (C a i) (x i)) = q

/-- The binary incidence matrix in source equation (4). -/
def occupationMatrix (C : OccupationClauses m n) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun a i => if (C a i).isSome then 1 else 0

/-- The right-hand side in source equation (4), formed from q and the negation counts. -/
def occupationRhs (C : OccupationClauses m n) (q : ℕ) (a : Fin m) : ZMod 2 :=
  (q : ZMod 2) + ((∑ i, if C a i = some true then 1 else 0 : ℕ) : ZMod 2)

private theorem literal_parity (sign : Option Bool) (x : ZMod 2) :
    (literalCount sign x : ZMod 2) =
      (if sign.isSome then 1 else 0) * x + (if sign = some true then 1 else 0) := by
  fin_cases x <;> cases sign with
  | none => decide
  | some negated => cases negated <;> decide

private theorem parity_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

/-- Clause parity agrees with the actual signed literal count, including negated literals. -/
theorem occupation_row_parity (C : OccupationClauses m n) (q : ℕ) (x : Fin n → ZMod 2) (a : Fin m) :
    (occupationMatrix C).mulVec x a = occupationRhs C q a ↔
      ((∑ i, literalCount (C a i) (x i) : ℕ) : ZMod 2) = (q : ZMod 2) := by
  let ν : ZMod 2 := ((∑ i, if C a i = some true then 1 else 0 : ℕ) : ZMod 2)
  have hcount : ((∑ i, literalCount (C a i) (x i) : ℕ) : ZMod 2) =
      (occupationMatrix C).mulVec x a + ν := by
    simp only [Nat.cast_sum, literal_parity, Matrix.mulVec, dotProduct, occupationMatrix,
      Matrix.of_apply, Finset.sum_add_distrib, ν, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
  rw [hcount]
  change (occupationMatrix C).mulVec x a = (q : ZMod 2) + ν ↔ _
  constructor
  · intro h
    rw [h, add_assoc, parity_add_self, add_zero]
  · intro h
    rw [← h, add_assoc, parity_add_self, add_zero]

/-- In particular, an occupation solution lies in the affine XOR search register. -/
theorem occupation_mem_xor (C : OccupationClauses m n) (q : ℕ) (x : Fin n → ZMod 2)
    (hx : OccupationSatisfied C q x) :
    (occupationMatrix C).mulVec x = occupationRhs C q := by
  funext a
  exact (occupation_row_parity C q x a).2 (congrArg (fun k : ℕ => (k : ZMod 2)) (hx a))

/-- The unrelaxed satisfying assignments. -/
def OccupationSolutions (C : OccupationClauses m n) (q : ℕ) :=
  {x : Fin n → ZMod 2 // OccupationSatisfied C q x}

noncomputable instance (C : OccupationClauses m n) (q : ℕ) :
    Fintype (OccupationSolutions C q) := by
  classical
  exact Subtype.fintype _

/-- Candidate assignments after solving the linear parity system. -/
abbrev OccupationCandidates (C : OccupationClauses m n) (q : ℕ) :=
  xorSolutionSet (occupationMatrix C) (occupationRhs C q)

instance (C : OccupationClauses m n) (q : ℕ) : DecidableEq (OccupationCandidates C q) :=
  inferInstanceAs (DecidableEq {x : Fin n → ZMod 2 // (occupationMatrix C).mulVec x = occupationRhs C q})

/-- Equation (7) marks candidates using the original occupation clauses. -/
def occupationMarked (C : OccupationClauses m n) (q : ℕ) : Finset (OccupationCandidates C q) := by
  classical
  exact Finset.univ.filter fun v => OccupationSatisfied C q v.1

/-- A candidate is marked exactly when it satisfies the original occupation formula. -/
theorem mem_occupationMarked (C : OccupationClauses m n) (q : ℕ) (v : OccupationCandidates C q) :
    v ∈ occupationMarked C q ↔ OccupationSatisfied C q v.1 := by
  classical
  simp [occupationMarked]

/-- The marked register and the original satisfying assignments are in bijection. -/
def occupationMarkedEquiv (C : OccupationClauses m n) (q : ℕ) :
    ↥(occupationMarked C q) ≃ OccupationSolutions C q where
  toFun v := ⟨v.1.1, (mem_occupationMarked C q v.1).1 v.2⟩
  invFun x :=
    let v : OccupationCandidates C q := ⟨x.1, occupation_mem_xor C q x.1 x.2⟩
    ⟨v, (mem_occupationMarked C q v).2 x.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- One deterministic scan of the reduced register checks each candidate exactly once. -/
def occupationScan (C : OccupationClauses m n) (q : ℕ) : List (OccupationCandidates C q) :=
  (Finset.univ : Finset (OccupationCandidates C q)).toList

/-- The same verification scan counts exact solutions, including zero in the two empty cases.
Its query count is the number of scanned candidates, with no verifier calls on inconsistent XOR. -/
theorem occupation_scan_and_count (C : OccupationClauses m n) (q : ℕ) :
    (occupationScan C q).Nodup ∧ (∀ v, v ∈ occupationScan C q) ∧
    (occupationMarked C q).card = Fintype.card (OccupationSolutions C q) ∧
    (occupationMarked C q = ∅ ↔ ¬ Nonempty (OccupationSolutions C q)) ∧
    (Nonempty (OccupationCandidates C q) →
      (occupationScan C q).length = 2 ^ (n - Matrix.rank (occupationMatrix C))) ∧
    (¬ Nonempty (OccupationCandidates C q) → (occupationScan C q).length = 0) := by
  classical
  have hc : (occupationMarked C q).card = Fintype.card (OccupationSolutions C q) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (occupationMarkedEquiv C q)
  refine ⟨Finset.nodup_toList _, fun v => by simp [occupationScan], hc, ?_, ?_, ?_⟩
  · rw [← Finset.card_eq_zero, hc, Fintype.card_eq_zero_iff]
    exact not_nonempty_iff.symm
  · intro h
    simpa only [occupationScan, Finset.length_toList, Finset.card_univ] using
      (card_xorSolutionSet_of_nonempty _ _ h)
  · intro h
    simpa only [occupationScan, Finset.length_toList, Finset.card_univ] using
      (Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h))

/-- The verified BBHT terminal law on the actual marked register. Positive terminal mass
can only return an original solution. For positive marked count, the same normalized
law has the displayed expected Boolean-query bound. -/
theorem occupation_bbht (C : OccupationClauses m n) (q : ℕ) (hV : 0 < (occupationMarked C q).card) :
    let V := occupationMarked C q
    let N := Fintype.card (OccupationCandidates C q)
    let sizes := ExponentialSizes N
    N = 2 ^ (n - Matrix.rank (occupationMatrix C)) ∧
    HasSum (TerminalMass V sizes) 1 ∧
    (∀ tr : TerminalTrace (OccupationCandidates C q) sizes,
      0 < TerminalMass V sizes tr → OccupationSatisfied C q (TerminalOutput tr).1) ∧
    ∃ cost : ℝ, HasSum (fun tr : TerminalTrace (OccupationCandidates C q) sizes =>
      TerminalMass V sizes tr * (TerminalBooleanQueries sizes tr : ℝ)) cost ∧
      0 ≤ cost ∧ cost ≤ (29 / 2 : ℝ) * Real.sqrt ((N : ℝ) / V.card) := by
  obtain ⟨v, _⟩ := Finset.card_pos.mp hV
  have hne : Nonempty (OccupationCandidates C q) := ⟨v⟩
  have hN := Fintype.card_pos_iff.mpr hne
  obtain ⟨hmass, hsupport, -, -, hcost, -⟩ :=
    (theorem3Corrected (I := OccupationCandidates C q) hN).1 (occupationMarked C q) hV
  refine ⟨card_xorSolutionSet_of_nonempty _ _ hne, hmass, ?_, hcost⟩
  intro tr htr
  apply (mem_occupationMarked C q _).1
  by_contra hnot
  linarith [(hsupport tr).2 hnot]

/-- A bounded run can return only an original solution. On a consistent XOR instance with
no original solutions, every finite budget yields the no-result outcome with probability one. -/
theorem occupation_bbht_empty (C : OccupationClauses m n) (q : ℕ)
    (hne : Nonempty (OccupationCandidates C q)) (stage budget : ℕ) :
    let V := occupationMarked C q
    let sizes := ExponentialSizes (Fintype.card (OccupationCandidates C q))
    (∀ v, ¬ OccupationSatisfied C q v.1 →
        FiniteBudgetMass V sizes stage budget (some v) = 0) ∧
    (¬ Nonempty (OccupationSolutions C q) → FiniteBudgetMass V sizes stage budget none = 1) := by
  dsimp only
  have h := theorem3Corrected (I := OccupationCandidates C q) (Fintype.card_pos_iff.mpr hne)
  constructor
  · intro v hv
    exact (h.2.1 (occupationMarked C q) stage budget).2.2 v
      (fun hm => hv ((mem_occupationMarked C q v).1 hm))
  · intro hnone
    rw [(occupation_scan_and_count C q).2.2.2.1.mpr hnone]
    exact h.2.2.1 stage budget

end Qatlib.Papers.ExactSat15.MainResults
