/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.VarianceFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Accumulation of errors on the other labels of a fixed support

The imaginary part is cubic per label. Its effect on the real part
is quadratic in the number of labels and sixth order in the angle.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Fixed

open Readout Estimate Greedy

variable {V P : Type} [Fintype P] [DecidableEq P] {m : ℕ}
variable {A : Drive V P m} {γ M : ℝ}

/-- An averaged cosine remains bounded by one in magnitude. -/
theorem unit (A : Drive V P m) (γ : ℝ) (S : Finset (Fin m)) :
    |cosine A γ S| ≤ 1 := bound _ fun _ => Real.abs_cos_le_one _

variable (ha : A.bounded) (hc : A.centered) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
include ha hc hγ hγ'

/-- The sine expectation has no linear term. -/
theorem cubic (S : Finset (Fin m)) : |sine A γ S| ≤ S.card * γ^3 := by
  induction S using Finset.induction_on with
  | empty => simp [sine,total,subtotal,Avg.constant]
  | @insert i S hi ih =>
    have he := sine_step A γ hi (fun _ => 1)
    simp only [one_mul,show localCos A γ i (fun _ => 1) = A.cosine i γ by
      simp [localCos,turn,Drive.cosine]] at he
    rw [sine,he,Finset.card_insert_of_notMem hi,Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (cosine_range ha hγ hγ' i).2.1]
    have h₁ := (mul_le_of_le_one_right
      (abs_nonneg (localSin A γ i fun _ => 1)) (unit A γ S)).trans
      (ordinary ha hγ hγ' hc i)
    have h₂ := (mul_le_of_le_one_left (abs_nonneg (sine A γ S))
      (cosine_range ha hγ hγ' i).2.2).trans ih
    linarith only [h₁,h₂]

/-- The lower bound on a merged cosine at any finite block size. -/
theorem damp (S : Finset (Fin m)) (hM : 0 ≤ M) (hv : ∀ i ∈ S, A.second i ≤ M) :
    Real.exp (-2*γ^2*M*S.card) ≤
      cosine A γ S + (S.card*γ^4 + (S.card:ℝ)^2*γ^6) := by
  induction S using Finset.induction_on with
  | empty => simp [cosine,total,subtotal,Avg.constant]
  | @insert i S hi ih =>
    have he := cosine_step A γ hi (fun _ => 1)
    simp only [one_mul,show localCos A γ i (fun _ => 1) = A.cosine i γ by
      simp [localCos,turn,Drive.cosine]] at he
    have hu : Real.exp (-2*γ^2*M*S.card) ≤ 1 := Real.exp_le_one_iff.mpr
      (by rw [neg_mul,neg_mul,neg_mul];exact neg_nonpos.mpr (by positivity))
    have h₁ := mul_le_mul_of_nonneg_right
      (exponential ha i (hv i (Finset.mem_insert_self _ _)) γ)
      (Real.exp_nonneg (-2*γ^2*M*S.card))
    have h₂ := mul_le_mul_of_nonneg_left hu (pow_nonneg hγ 4)
    have h₃ := mul_le_mul_of_nonneg_left
      (ih fun t ht => hv t (Finset.mem_insert_of_mem ht)) (cosine_range ha hγ hγ' i).2.1
    have h₄ := mul_le_mul_of_nonneg_right (cosine_range ha hγ hγ' i).2.2
      (by positivity : 0 ≤ S.card*γ^4 + (S.card:ℝ)^2*γ^6)
    have h₅ : localSin A γ i (fun _ => 1) * sine A γ S ≤ γ^3 * (S.card*γ^3) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (ordinary ha hγ hγ' hc i) (cubic ha hc hγ hγ' S)
        (abs_nonneg _) (by positivity)
    rw [cosine,he,Finset.card_insert_of_notMem hi,Nat.cast_succ,mul_add,mul_one,
      Real.exp_add]
    linarith only [h₁,h₂,h₃,h₄,h₅,show 0 ≤ (S.card:ℝ)*γ^6 by positivity,
      pow_nonneg hγ 6]

end Qatlib.Papers.QAOACSP16.MainResults.Fixed
