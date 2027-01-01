/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.DensePass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The uncompressed iteration and its cubic-depth work bound

The initial matrix uses a constant message. Every later pass reads
only the previous square array. No exponential is recomputed for a
second output entry of the same path.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


namespace Loops

variable (β γ : Fin p → ℝ)

def dense : ℕ → Square p × ℕ
  | 0 => densePass β (fun _ => (1,0))
  | n+1 =>
    let M := dense n
    let y := densePass β (denseExp γ M.1)
    (y.1,M.2+y.2)

theorem dense_spec (n : ℕ) :
    dense β γ n = (G β γ n,(2*4^p)*(denseCells p 0+n*denseCells p (expCost p))) := by
  induction n with
  | zero =>
    rw [dense,zero_mul,add_zero]
    exact densePass_spec β γ (m := 0) _ fun _ => rfl
  | succ n ih =>
    have he (a : Bits p) : denseExp γ (G β γ n) a = (H β γ (n+1) a,expCost p) := by
      rw [denseExp_spec,H_matrix]
    simp only [dense,ih,densePass_spec β γ _ he]
    congr 1
    ring

def denseProgram :=
  let M := dense β γ p
  let y := sum (2*p+1) fun j => ((Gamma γ j : ℂ) * M.1 (middle p) j ^ 2,0)
  (Complex.I / 2 * y.1,M.2 + y.2 + 1)

theorem denseProgram_spec : denseProgram β γ =
    (nuPInf β γ,(2*4^p)*(denseCells p 0+p*denseCells p (expCost p)) + (2*p+1) + 1) := by
  let f (j : Pos p) := (Gamma γ j : ℂ) * G β γ p (middle p) j ^ 2
  have he := sum_spec (fun j => (f j,0)) f (fun _ => rfl)
  simp only [denseProgram,dense_spec]
  unfold f at he
  rw [he]
  simp only [Nat.zero_add,mul_one]
  rfl

private theorem denseCells_le (hp : 0 < p) :
    denseCells p 0 + p*denseCells p (expCost p) ≤ 58*p^3 := by
  have h : denseCells p (expCost p) ≤ 29*p^2 := by
    unfold denseCells expCost
    nlinarith
  have hz : denseCells p 0 ≤ denseCells p (expCost p) := by
    unfold denseCells
    omega
  have he := Nat.mul_le_mul_left p h
  have ha : p^2 ≤ p^3 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ hp
  linarith only [he,h,hz,ha]

/-- Eq. (3.10) evaluated using the original full table for each depth. -/
theorem dense_bound (hp : 0 < p) :
    (denseProgram β γ).1 = nuPInf β γ ∧ (denseProgram β γ).2 ≤ 120*p^3*4^p := by
  rw [denseProgram_spec]
  refine ⟨rfl,?_⟩
  have ht : 2*p+1+1 ≤ 4*(p^3*4^p) := by
    have hl : p ≤ p^3 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 3 by decide)
    have hr : p^3 ≤ p^3 * 4^p := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have he := Nat.mul_le_mul_left (2*4^p) (denseCells_le hp)
  dsimp only
  linarith only [he,ht]

end Loops

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
