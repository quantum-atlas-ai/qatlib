/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.GrowingProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Work bound independent of arity for scalar exponentiation

When raising one scalar to an integer power is one cell, the
leading constant in O(p² 4^p) is independent of the arity.
With square-and-multiply the additional bit-length cost applies
only to the powered matrices and the final row, not to all paths.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Growing

open Message.Loops
variable {p : ℕ} (binary : Bool) (k : ℕ)

/-- Total number of histories visited including the initialization.
The number is independent of q. -/
theorem count_paths (p : ℕ) :
    (Message.histories p 0).card + Message.visits p p ≤ 6*4^p := by
  have h : (Message.histories p 0).card ≤ 2*4^p := by
    rw [← Message.count]
    exact Finset.card_le_univ _
  linarith only [h,Message.visits_bound p]

/-- Full cost before specializing the scalar exponentiation model. -/
theorem total_le (hp : 0 < p) :
    total binary k p ≤ 174 * p^2 * 4^p +
      9 * p^3 * (powerCharge binary k + 1) +
      (2*p+1)*(powerCharge binary (k+1)+2)+1 := by
  have hc : denseCells p (expCost p) ≤ 29 * p^2 := by
    unfold denseCells expCost
    nlinarith
  have hz : denseCells p 0 ≤ 29 * p^2 := by unfold denseCells;nlinarith
  have h₁ := Nat.mul_le_mul_left (Message.histories p 0).card hz
  have h₂ := Nat.mul_le_mul_left (Message.visits p p) hc
  have h₃ := Nat.mul_le_mul_right (29*p^2) (count_paths p)
  have hs : (2*p+1)^2 ≤ 9*p^2 := by nlinarith
  have h₄ := Nat.mul_le_mul_right (powerCharge binary k+1) (Nat.mul_le_mul_left p hs)
  rw [total,passTotal]
  simp only [stepWork,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    smul_eq_mul,← Finset.sum_mul]
  rw [← Message.visits]
  linarith only [h₁,h₂,h₃,h₄]

/-- Fold the extra matrix work into the fixed-arity coefficient. -/
theorem uniform_estimate (hp : 0 < p) :
    total binary k p ≤
      (190+9*powerCharge binary k+3*powerCharge binary (k+1))*p^2*4^p := by
  refine (total_le binary k hp).trans ?_
  have hc : p^3 ≤ p^2 * 4^p := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (size_le p)
  have h₁ := Nat.mul_le_mul_right (powerCharge binary k + 1) hc
  have h₂ : p ≤ p^2*4^p :=
    (show p ≤ p^3 by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 3 by decide)).trans hc
  have h₃ := Nat.mul_le_mul_right (powerCharge binary (k+1) + 2)
    (show 2*p+1 ≤ 3*(p^2*4^p) by omega)
  linarith only [h₁,h₂,h₃,hp]

/-- Space for two banks, the powered matrix and a visit accumulator. -/
abbrev MatrixAddress (p : ℕ) := Fin 4 × Message.Pos p × Message.Pos p

/-- The live numerical matrices have quadratic capacity. No table
indexed by all the histories is used. -/
theorem matrix_slots (hp : 0 < p) :
    Fintype.card (MatrixAddress p) = 4*(2*p+1)^2 ∧
    Fintype.card (MatrixAddress p) ≤ 36*p^2 := by
  simp only [MatrixAddress,Message.Pos,Fintype.card_prod,Fintype.card_fin,pow_two]
  exact ⟨trivial,by nlinarith⟩

variable [NeZero k] (β γ : Fin p → ℝ)

/-- The same streamed values with the two different power charges,
and an explicit q-independent bound if a power is one operation. -/
theorem algorithm_bounds (hp : 0 < p) :
    (evaluate false k β γ).1 = infiniteValue k β γ ∧
    (evaluate true k β γ).1 = infiniteValue k β γ ∧
    (evaluate false k β γ).2 ≤ 202*p^2*4^p ∧
    (evaluate true k β γ).2 ≤
      174*p^2*4^p + 9*p^3*(2*digits k+1) + (2*p+1)*(2*digits (k+1)+2)+1 ∧
    Fintype.card (MatrixAddress p) ≤ 36*p^2 := by
  rw [evaluate_spec,evaluate_spec]
  exact ⟨rfl,rfl,uniform_estimate false k hp,total_le true k hp,(matrix_slots hp).2⟩

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Growing
