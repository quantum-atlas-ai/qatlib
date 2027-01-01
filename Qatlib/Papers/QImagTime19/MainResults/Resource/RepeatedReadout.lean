/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independent repetitions of binary QITE measurements

Each trial uses a fresh input, with outcomes +1 and −1. The
sample space is the finite set of complete bit records. The variance
calculation uses this product law, so no independence of errors in a
noisy feedback trajectory is presumed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.RepeatedReadout

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]

/-- Product probability mass of an entire record. -/
def probability (p : I → O → ℝ) (ω : I → O) : ℝ := ∏ i, p i (ω i)

omit [DecidableEq I] [Fintype O] in
theorem nonneg {p : I → O → ℝ} (h : ∀ i x, 0 ≤ p i x) (ω : I → O) :
    0 ≤ probability p ω := Finset.prod_nonneg fun i _ => h i _

theorem normalized {p : I → O → ℝ} (h : ∀ i, ∑ x, p i x = 1) :
    ∑ ω, probability p ω = 1 := by
  unfold probability
  rw [← Fintype.prod_sum p]
  simp [h]

/-- Expectation of a function of one coordinate only. -/
theorem coordinate {p : I → O → ℝ} (h : ∀ i, ∑ x, p i x = 1) (i : I) (f : O → ℝ) :
    (∑ ω, probability p ω * f (ω i)) = ∑ x, p i x * f x := by
  let g (j : I) (x : O) := p j x * if i = j then f x else 1
  have he (j : I) : (∑ x, g j x) = if i = j then ∑ x, p j x * f x else 1 := by
    by_cases h' : i = j <;> simp [g,h',h]
  calc
    _ = ∑ ω : I → O, ∏ j, g j (ω j) := by
      apply Finset.sum_congr rfl
      intro ω _
      simp only [g, probability, Finset.prod_mul_distrib, Fintype.prod_ite_eq]
    _ = _ := by rw [← Fintype.prod_sum g]; simp_rw [he, Fintype.prod_ite_eq]

/-- A centered factor at i makes the cross term with j vanish. -/
theorem centered {p : I → O → ℝ} {i j : I} (hij : i ≠ j)
    (f g : O → ℝ) (hf : ∑ x, p i x * f x = 0) :
    ∑ ω, probability p ω * (f (ω i) * g (ω j)) = 0 := by
  let q (k : I) (x : O) :=
    p k x * ((if i = k then f x else 1) * (if j = k then g x else 1))
  calc
    _ = ∑ ω : I → O, ∏ k, q k (ω k) := by
      apply Finset.sum_congr rfl
      intro ω _
      simp only [q, probability, Finset.prod_mul_distrib, Fintype.prod_ite_eq]
    _ = _ := by
      rw [← Fintype.prod_sum q]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [q,hij.symm] using hf)

/-- Encode true as the positive eigenvalue. -/
def sign (x : Bool) : ℝ := if x then 1 else -1

/-- Distribution of one sign of mean μ. -/
def chance (μ : ℝ) (x : Bool) : ℝ := (1 + sign x * μ) / 2

theorem sign_nonneg {μ : ℝ} (h : |μ| ≤ 1) (x : Bool) : 0 ≤ chance μ x := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  cases x <;> simp only [chance,sign, Bool.false_eq_true, ↓reduceIte] <;> linarith

theorem sign_sum (μ : ℝ) : ∑ x, chance μ x = 1 := by
  rw [Fintype.sum_bool]
  simp [chance,sign]
  ring

private theorem unbias (μ : ℝ) : ∑ x, chance μ x * (sign x - μ) = 0 := by
  rw [Fintype.sum_bool]
  simp [chance,sign]
  ring

private theorem variance (μ : ℝ) : ∑ x, chance μ x * (sign x - μ)^2 = 1 - μ^2 := by
  rw [Fintype.sum_bool]
  simp [chance,sign]
  ring

/-- The law of R independent copies of a single setting. -/
def law (μ : ℝ) (R : ℕ) : (Fin R → Bool) → ℝ :=
  probability (fun _ => chance μ)

theorem law_nonneg {μ : ℝ} (h : |μ| ≤ 1) (R : ℕ) (ω : Fin R → Bool) :
    0 ≤ law μ R ω := nonneg (fun _ => sign_nonneg h) ω

theorem law_sum (μ : ℝ) (R : ℕ) : ∑ ω, law μ R ω = 1 :=
  normalized (fun _ => sign_sum μ)

/-- Arithmetic mean of the measured signs. -/
def average {R : ℕ} (ω : Fin R → Bool) : ℝ := (∑ i, sign (ω i)) / R

private theorem second (μ : ℝ) (R : ℕ) :
    (∑ ω, law μ R ω * (∑ i, (sign (ω i) - μ))^2) = R * (1 - μ^2) := by
  let f (x : Bool) := sign x - μ
  have hs (i j : Fin R) :
      (∑ ω, law μ R ω * (f (ω i) * f (ω j))) = if i = j then 1 - μ^2 else 0 := by
    by_cases h : i = j
    · subst j
      simp only [↓reduceIte, ← sq]
      exact (coordinate (p := fun _ => chance μ) (fun _ => sign_sum μ) i
        (fun x => f x ^ 2)).trans (variance μ)
    · rw [ite_eq_right h]
      exact centered h f f (unbias μ)
  calc
    _ = ∑ i : Fin R, ∑ j : Fin R, ∑ ω, law μ R ω * (f (ω i) * f (ω j)) := by
      simp only [sq, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp [hs, mul_sub]

/-- Exact mean squared error for R independent binary trials. -/
theorem mse (μ : ℝ) {R : ℕ} (hR : 0 < R) :
    (∑ ω, law μ R ω * (average ω - μ)^2) = (1 - μ^2) / R := by
  have he (ω : Fin R → Bool) : average ω - μ = (∑ i, (sign (ω i) - μ)) / R := by
    rw [average, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [he, div_pow, ← mul_div_assoc]
  rw [← Finset.sum_div]
  rw [second]
  field_simp

end Qatlib.Papers.QImagTime19.MainResults.Resource.RepeatedReadout
