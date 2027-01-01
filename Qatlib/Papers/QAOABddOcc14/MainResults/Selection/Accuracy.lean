/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Selection.Pick
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Finite rational preprocessing for an arbitrary requested accuracy
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Selection

variable {n : ℕ}

open scoped BigOperators
open Incidence Readout

variable {A : E3Instance n} {p : Triple n} {D : ℕ}

open GridBound (width)
open Expansion
open scoped Nat

variable {N k : ℕ}

/-- Mesh subdivisions for additive error at most 1/L. -/
def subdivisions (m L : ℕ) := 8*m^2*L + 1

/-- Odd Taylor degree for the same tolerance. -/
def precision (m L : ℕ) := 18*m*L + 1

/-- A coarse elementary bound is enough to keep both search parameters
polynomial in the input size and inverse precision. -/
theorem geometric (j : ℕ) : ((j:ℝ) + 9) * (9/10:ℝ)^j ≤ 9 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,show 0 ≤ (j:ℝ) * (9/10:ℝ)^j by positivity]

/-- The two contributions to the additive error sum to at most 1/L. -/
theorem tolerance (m : ℕ) {L : ℕ} (hL : 0 < L) :
    4 * (m:ℝ)^2 / subdivisions m L + m * (9/10:ℝ)^(precision m L + 2) ≤ 1/L := by
  have h₁ : 4 * (m:ℝ)^2 / subdivisions m L ≤ 1/(2*L:ℝ) := by
    unfold subdivisions
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h₂ : (m:ℝ) * (9/10:ℝ)^(precision m L + 2) ≤ 1/(2*L:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hi := geometric (precision m L + 2)
    have hp : (0:ℝ) ≤ (9/10:ℝ)^(precision m L + 2) := by positivity
    unfold precision at *
    push_cast at hi
    linarith only [hi,hp]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The chosen phase index requires only integer and rational operations
on local tables. The physical phase multiplies the selected ratio by
the single common factor 1/(10 sqrt D). -/
def chosen (A : E3Instance n) (D L : ℕ) : ℚ :=
  relative (pick A D (subdivisions A.numEquations L) (precision A.numEquations L))

/-- The resulting physical circuit is within 1/L of every setting in the
printed interval. No oracle for real roots or exact trigonometric
comparisons appears in the choice of index. -/
theorem approximate (hb : A.BoundedOccurrence D) (hd : 0 < D) {L : ℕ} (hL : 0 < L) :
    |width D * chosen A D L| ≤ width D ∧
      ∀ γ : ℝ, |γ| ≤ width D → qaoaExp A (-γ) (Real.pi/4) -
        qaoaExp A (-(width D * chosen A D L)) (Real.pi/4) ≤ 1/(L:ℝ) := by
  have hN : 0 < subdivisions A.numEquations L := Nat.succ_pos _
  have hk : Odd (precision A.numEquations L) :=
    ⟨9 * A.numEquations * L,by unfold precision;ring⟩
  refine ⟨sample_le D hN (pick A D _ (precision A.numEquations L)),fun γ hg => ?_⟩
  exact (regret hb hd hk hN hg).trans (tolerance _ hL)

end Qatlib.Papers.QAOABddOcc14.MainResults.Selection
