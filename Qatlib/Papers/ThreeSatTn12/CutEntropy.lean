/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.ThreeSatTn12.MainResults.ClauseTensor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-! # An explicit family attaining volume-order cut entropy

The capacity discussion on p. 7 of arXiv:1105.3201v2 concerns suitable
nonlocal cuts. Here four clauses on each triple (left bit, right bit, shared
auxiliary) forbid both unequal pairs for either value of the auxiliary.
All three ports of each clause use distinct variables. The auxiliary stays
on the right of the cut. Entropy is measured in bits.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.ThreeSatTn12.CutEntropy

open Qatlib.Papers.ThreeSatTn12.MainResults

abbrev Bits (k : ℕ) := Fin k → Bool
abbrev Vars (k : ℕ) := (Fin k ⊕ Fin k) ⊕ Unit
abbrev Clauses (k : ℕ) := Fin k × Bool × Bool

/-- Each clause connects a corresponding left/right bit pair and the shared auxiliary. -/
def ports {k : ℕ} (c : Clauses k) : Fin 3 → Vars k :=
  ![.inl (.inl c.1), .inl (.inr c.1), .inr ()]

/-- The forbidden words exhaust the unequal left/right pairs, for either auxiliary. -/
def forbidden {k : ℕ} (c : Clauses k) : Triple := ![c.2.1, !c.2.1, c.2.2]

/-- A physical assignment, partitioned across the cut. -/
def assign {k : ℕ} (x y : Bits k) (a : Bool) : Vars k → Bool :=
  Sum.elim (Sum.elim x y) (fun _ => a)

/-- The exact clauses force bitwise equality across the cut. -/
theorem satisfies_iff {k : ℕ} (x y : Bits k) (a : Bool) :
    Satisfies ports forbidden (assign x y a) ↔ x = y := by
  constructor
  · intro hs
    funext i
    by_contra h
    apply hs (i, x i, a)
    funext j
    fin_cases j
    · rfl
    · change y i = !(x i)
      cases hx : x i <;> cases hy : y i <;> simp_all
    · rfl
  · rintro rfl c he
    have h₀ := congrFun he 0
    have h₁ := congrFun he 1
    change x c.1 = c.2.1 at h₀
    change x c.1 = !c.2.1 at h₁
    cases hb : c.2.1 <;> simp_all

/-- The paper's corrected clause-tensor contraction is the diagonal coefficient matrix,
duplicated for the two unobserved values of the auxiliary. -/
theorem cut_coefficient {k : ℕ} (x y : Bits k) (a : Bool) :
    tensorCoefficient ports forbidden allowedClause (assign x y a) = if x = y then 1 else 0 := by
  simp [corrected_coefficient, solutionIndicator, satisfies_iff]

/-- Tracing the right half out of the unnormalized solution state gives two times the identity. -/
theorem cut_gram {k : ℕ} (x z : Bits k) :
    (∑ y : Bits k, ∑ a : Bool,
      tensorCoefficient ports forbidden allowedClause (assign x y a) *
      tensorCoefficient ports forbidden allowedClause (assign z y a)) = if x = z then 2 else 0 := by
  classical
  simp_rw [cut_coefficient]
  by_cases he : x = z <;> simp [he, eq_comm]

/-- The trace used to normalize the reduced state is twice the number of binary words. -/
theorem gram_trace (k : ℕ) :
    (∑ x : Bits k, (∑ y : Bits k, ∑ a : Bool,
      tensorCoefficient ports forbidden allowedClause (assign x y a) *
      tensorCoefficient ports forbidden allowedClause (assign x y a))) = 2 ^ k * 2 := by
  simp_rw [cut_gram, ite_true]
  simp [Bits]

/-- With the diagonal entries of the cut Gram matrix divided by its trace, the
entropy is exactly k bits on 2k+1 variables. -/
theorem cut_entropy_bits (k : ℕ) :
    let weight : ℝ := 2 / ((2 : ℝ) ^ k * 2)
    (-(∑ _ : Bits k, weight * Real.log weight)) / Real.log 2 = k := by
  have hw : (2 : ℝ) / (2 ^ k * 2) = (2 ^ k : ℝ)⁻¹ := by field_simp
  dsimp only
  rw [hw, Real.log_inv, Real.log_pow]
  simp [Bits, nsmul_eq_mul]
  exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

end Qatlib.Papers.ThreeSatTn12.CutEntropy
