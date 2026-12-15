/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic

/-!
# Weighted trace and mismatch bounds

Finite weighted Cauchy–Schwarz and trace inequalities furnish a dual bound
under feasibility hypotheses. The deficit estimates keep the weights explicit.
-/

@[expose] public section

namespace Qatlib.Concepts.SemidirectHSP.WeightedTrace

open Finset
open scoped BigOperators


/-- Weighted cauchy–schwarz. -/
theorem weighted_cs {ι : Type*} (s : Finset ι) (x z : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i ∈ s, x i * z i) ^ 2 ≤ (∑ i ∈ s, x i) * ∑ i ∈ s, x i * z i ^ 2 := by
  have key := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (x i))
    (fun i => Real.sqrt (x i) * z i)
  have h1 : ∀ i ∈ s, Real.sqrt (x i) * (Real.sqrt (x i) * z i) = x i * z i := by
    intro i _
    rw [← mul_assoc, Real.mul_self_sqrt (hx i)]
  have h2 : ∀ i ∈ s, (Real.sqrt (x i) * z i) ^ 2 = x i * z i ^ 2 := by
    intro i _
    rw [mul_pow, Real.sq_sqrt (hx i)]
  have h3 : ∀ i ∈ s, Real.sqrt (x i) ^ 2 = x i := by
    intro i _
    exact Real.sq_sqrt (hx i)
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h3, Finset.sum_congr rfl h2] at key
  exact key

/-- Dual feas. -/
theorem dual_feas {ι : Type*} (s : Finset ι) (η z : ι → ℝ) (_hη : ∀ i, 0 ≤ η i) :
    (∑ i ∈ s, Real.sqrt (η i) * z i) ^ 2
      ≤ (∑ i ∈ s, Real.sqrt (η i)) * ∑ i ∈ s, Real.sqrt (η i) * z i ^ 2 :=
  weighted_cs s (fun i => Real.sqrt (η i)) z (fun i => Real.sqrt_nonneg (η i))

/-- Dual trace. -/
theorem dual_trace {ι : Type*} (s : Finset ι) (η : ι → ℝ) (Q M : ℝ) :
    ∑ i ∈ s, (∑ j ∈ s, Real.sqrt (η j)) * Real.sqrt (η i) / (Q * M)
      = (∑ j ∈ s, Real.sqrt (η j)) ^ 2 / (Q * M) := by
  rw [← Finset.sum_div, ← Finset.mul_sum]
  ring

/-- Sum upper bound square sum sqrt. -/
theorem sum_le_sq_sum_sqrt {ι : Type*} (s : Finset ι) (η : ι → ℝ) (hη : ∀ i, 0 ≤ η i) :
    ∑ i ∈ s, η i ≤ (∑ i ∈ s, Real.sqrt (η i)) ^ 2 := by
  have hexp : (∑ i ∈ s, Real.sqrt (η i)) ^ 2 = ∑ i ∈ s, ∑ j ∈ s,
      Real.sqrt (η i) * Real.sqrt (η j) := by
    rw [sq, Finset.sum_mul_sum]
  rw [hexp]
  refine Finset.sum_le_sum fun i hi => ?_
  calc η i = Real.sqrt (η i) * Real.sqrt (η i) := (Real.mul_self_sqrt (hη i)).symm
    _ ≤ ∑ j ∈ s, Real.sqrt (η i) * Real.sqrt (η j) :=
        Finset.single_le_sum
          (f := fun j => Real.sqrt (η i) * Real.sqrt (η j))
          (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hi

/-- Deficit split. -/
theorem deficit_split {X A B Y : ℝ} (h1 : Y ≤ A) (h2 : A ≤ B) (h3 : B ≤ X) :
    0 ≤ A - Y ∧ 0 ≤ B - A ∧ 0 ≤ X - B ∧ X - Y = (A - Y) + (B - A) + (X - B) := by
  refine ⟨by linarith, by linarith, by linarith, by ring⟩

/-- Ledger mono. -/
theorem ledger_mono {ι : Type*} (s : Finset ι) (η e₁ e₂ : ι → ℝ)
    (hη : ∀ i, 0 ≤ η i) (hpos : ∀ i, 0 < e₁ i) (hle : ∀ i, e₁ i ≤ e₂ i) :
    ∑ i ∈ s, η i / Real.sqrt (e₂ i) ≤ ∑ i ∈ s, η i / Real.sqrt (e₁ i) := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : 0 < Real.sqrt (e₁ i) := Real.sqrt_pos.mpr (hpos i)
  have h2 : Real.sqrt (e₁ i) ≤ Real.sqrt (e₂ i) := Real.sqrt_le_sqrt (hle i)
  exact div_le_div_of_nonneg_left (hη i) h1 h2

/-- Mismatch penalty. -/
theorem mismatch_penalty {ι : Type*} (s : Finset ι) (η e : ι → ℝ) (δ : ℝ)
    (hη : ∀ i, 0 ≤ η i) (hδ : 0 ≤ 1 - δ)
    (h : ∀ i ∈ s, (1 - δ) * Real.sqrt (η i) ≤ η i / Real.sqrt (e i)) :
    (1 - δ) ^ 2 * (∑ i ∈ s, Real.sqrt (η i)) ^ 2
      ≤ (∑ i ∈ s, η i / Real.sqrt (e i)) ^ 2 := by
  have hsum : (1 - δ) * (∑ i ∈ s, Real.sqrt (η i)) ≤ ∑ i ∈ s, η i / Real.sqrt (e i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum h
  have h1 : 0 ≤ (1 - δ) * (∑ i ∈ s, Real.sqrt (η i)) :=
    mul_nonneg hδ (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  have h2 : 0 ≤ ∑ i ∈ s, η i / Real.sqrt (e i) :=
    Finset.sum_nonneg fun i _ => div_nonneg (hη i) (Real.sqrt_nonneg _)
  calc (1 - δ) ^ 2 * (∑ i ∈ s, Real.sqrt (η i)) ^ 2
      = ((1 - δ) * (∑ i ∈ s, Real.sqrt (η i))) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, η i / Real.sqrt (e i)) ^ 2 := by
        exact pow_le_pow_left₀ h1 hsum 2

end Qatlib.Concepts.SemidirectHSP.WeightedTrace
