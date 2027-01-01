/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CentredRate

@[expose] public section

/-!
# A sufficient number of repetitions in the general centred model

The integer schedule caps the growth of the nonunitary truncation. For a
fixed model and time it is quadratic in inverse accuracy, matching the
worst-case lower bound.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Centred

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Thermal (Joint coefficient)

variable {D m : ℕ}

/-- A single threshold for both norm growth and accuracy. -/
def work (m : ℕ) (b C ε : ℝ) := max (m * b) (Real.exp 1 * C / ε)

/-- Number of passes including the unit-step threshold. -/
def rounds (t W : ℝ) : ℕ := ⌈max t (t ^ 3 * W ^ 2)⌉₊

theorem rounds_spec {t : ℝ} (ht : 0 < t) (W : ℝ) :
    0 < rounds t W ∧ t / rounds t W ≤ 1 ∧
    t * Real.sqrt (t / rounds t W) * W ≤ 1 ∧
    (rounds t W : ℝ) < max t (t ^ 3 * W ^ 2) + 1 := by
  have hu : max t (t ^ 3 * W ^ 2) ≤ (rounds t W : ℝ) := Nat.le_ceil _
  have h := (le_max_left _ _).trans hu
  have hn := ht.trans_le h
  refine ⟨by exact_mod_cast hn, (div_le_one hn).2 h, ?_,
    Nat.ceil_lt_add_one (ht.le.trans (le_max_left _ _))⟩
  have hh : (t * Real.sqrt (t / rounds t W) * W) ^ 2 ≤ 1 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      show t^2 * (t / rounds t W) * W^2 = t^3 * W^2 / rounds t W by ring,
      div_le_one hn]
    exact (le_max_right _ _).trans hu
  nlinarith

theorem schedule {G : GKSL D} {E B : Fin m → Operator 2} {J : Fin m → Joint D}
    (hm : 0 < m) (he : ∀ i, (E i).IsHermitian) (hj : ∀ i, (J i).IsHermitian)
    (hb : ∀ i, IsDensityOperator (B i)) (hc : ∀ i, CentredAt (J i) (B i))
    (hg : Matches G J B) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    let b := residualRate hm G.ham E J
    let W := work m b (coefficient G m (rate hm G.ham J) b) ε
    let n := rounds t W
    let M := baths G.ham E J t n
    0 < n ∧ correspondenceError G M B t n ≤ ε ∧ secondError G M B t n ≤ ε ∧
    ((m*n : ℕ) : ℝ) < m * (max t (t ^ 3 * W ^ 2) + 1) := by
  let b := residualRate hm G.ham E J
  let C := coefficient G m (rate hm G.ham J) b
  let W := work m b C ε
  let n := rounds t W
  let x := t * Real.sqrt (t / n)
  have hx : 0 ≤ x := by unfold x; positivity
  have hC : 0 ≤ C := Thermal.coefficient_nonneg _ _ (rate_nonneg _ _ _)
    (residual_nonneg _ _ _ _)
  obtain ⟨hn,hs,hg',hn'⟩ := rounds_spec ht W
  have h₁ : x * (m * b) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (show m * b ≤ W from le_max_left _ _) hx).trans hg'
  have h₂ : x * (Real.exp 1 * C / ε) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (show Real.exp 1 * C / ε ≤ W from le_max_right _ _) hx).trans hg'
  have h₃ : Real.exp (x * (m * b)) * (x * C) ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₁) (mul_nonneg hx hC)).trans ?_
    rw [← mul_div_assoc, div_le_one hε] at h₂
    linarith
  obtain ⟨hf,ht'⟩ := max_le_iff.mp ((comparison hm he hj hb hc hg ht hn hs).trans h₃)
  refine ⟨hn,hf,ht',?_⟩
  rw [Nat.cast_mul]
  exact mul_lt_mul_of_pos_left hn' (by positivity)

end Qatlib.Papers.RepeatedLind23.MainResults.Centred
