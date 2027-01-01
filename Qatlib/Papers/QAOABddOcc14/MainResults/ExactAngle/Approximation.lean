/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Factorial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Explicit integer samples at all cosine frequencies

The scale is allowed to have either sign. A single error constant works
for the whole frequency list, and no trigonometric evaluation appears
in the integer computation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite

open Polynomial Complex

/-- Common signed denominator of all samples at a fixed p. -/
def denominator (M N p : ℕ) : ℤ :=
  let f := kernel M N
  (M : ℤ)^(size f p) * (total f p).eval 0

/-- Integer numerator for one sample. -/
def numerator (M N p j : ℕ) : ℤ :=
  let f := kernel M N
  clear M (size f p) j (total f p)

/-- Error from applying the analytic Hermite estimate and clearing
the common denominator. -/
theorem individual {M : ℕ} {θ : ℝ} (hm : (M : ℝ) * θ ^ 2 = 1) (N j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℕ, 0 < p →
      |(denominator M N p : ℝ) * Real.cos (j * θ) - numerator M N p j| ≤ B^p := by
  let f := kernel M N
  obtain ⟨B,hB,h⟩ := exponential_bound f (ray θ j)
  have hb : 0 < B := zero_lt_one.trans_le hB
  refine ⟨(M : ℝ)^(1+f.natDegree) * B, by positivity, fun p hp => ?_⟩
  have e := (abs_re_le_norm _).trans (h p hp)
  rw [sub_re, mul_re, ray_cos] at e
  simp only [intCast_re, intCast_im, mul_zero, sub_zero] at e
  change |(↑((M : ℤ) ^ (size f p) * (total f p).eval 0) : ℝ) * Real.cos (j * θ) -
    clear M (size f p) j (total f p)| ≤ _
  rw [clear_eq hm j (total_degree f p), Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (M : ℝ)^(size f p)),
    mul_pow, ← pow_mul, mul_comm (1 + f.natDegree), mul_comm (↑((total f p).eval 0) : ℝ)]
  exact mul_le_mul_of_nonneg_left e (by positivity)

/-- A single frequency-independent error factor works for each fixed
bounded family, before any numerical instance is supplied. -/
theorem simultaneous {M : ℕ} {θ : ℝ} (hm : (M : ℝ) * θ ^ 2 = 1) (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p : ℕ, 0 < p → ∀ j ≤ N,
      |(denominator M N p : ℝ) * Real.cos (j * θ) - numerator M N p j| ≤ B^p := by
  choose C hc he using individual hm N
  let u := Finset.range (N+1)
  have hn : u.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨max (u.sup' hn C) 1,le_max_right _ _,fun p hp j hj => ?_⟩
  apply (he j p hp).trans
  exact pow_le_pow_left₀ (hc j)
    ((Finset.le_sup' C (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_left _ _)) _

variable {ι : Type} [Fintype ι]

/-- Evaluate an integer cosine sum using the explicit integer samples. -/
def combine (M N p : ℕ) (j : ι → ℕ) (a : ι → ℤ) :=
  ∑ i, a i * numerator M N p (j i)

/-- The true value whose sign is to be decided. -/
def cosineSum (θ : ℝ) (j : ι → ℕ) (a : ι → ℤ) : ℝ :=
  ∑ i, (a i : ℝ) * Real.cos (j i * θ)

/-- Sum of the absolute weights. -/
def mass (a : ι → ℤ) := ∑ i, (a i).natAbs

/-- Perturbation is bounded by the sum of absolute weights, with no
assumption on their signs or on repeated frequencies. -/
theorem combined_error {M N p : ℕ} {θ E : ℝ} (j : ι → ℕ) (a : ι → ℤ)
    (hj : ∀ i, j i ≤ N)
    (he : ∀ k ≤ N, |(denominator M N p : ℝ) * Real.cos (k * θ) - numerator M N p k| ≤ E) :
    |(denominator M N p : ℝ) * cosineSum θ j a - combine M N p j a| ≤ (mass a : ℝ) * E := by
  rw [cosineSum, combine, mass, Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Nat.cast_sum, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Int.cast_mul, mul_left_comm (denominator M N p : ℝ), ← mul_sub, abs_mul,
    ← Int.cast_natCast ((a i).natAbs), Int.natCast_natAbs, Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (he _ (hj i)) (abs_nonneg _)

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite
