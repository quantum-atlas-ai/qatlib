/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic

/-!
# Fiber mass and periodic counts

Counts finite fibers, relates their occupancy to mass, and proves diagonal and
blind bounds for the success expressions.
-/

@[expose] public section

namespace Qatlib.Concepts.SemidirectHSP.FiberMass

open Finset
open scoped BigOperators


variable {α ι : Type*} [Fintype α] [DecidableEq ι]

/-- Sum fiber cardinality. -/
theorem sum_fiber_card (f : α → ι) :
    (∑ y ∈ Finset.univ.image f, (Finset.univ.filter (fun x => f x = y)).card)
      = Fintype.card α := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset α))
    (t := (Finset.univ.image f : Finset ι)) (f := f) (by
      intro x _
      exact Finset.mem_image_of_mem f (Finset.mem_univ x))
  simpa using h.symm

/-- Fiber positivity equivalence. -/
theorem fiber_pos_iff (f : α → ι) (w : ι) :
    0 < (Finset.univ.filter (fun x => f x = w)).card ↔ w ∈ Finset.univ.image f := by
  classical
  rw [Finset.card_pos, Finset.mem_image]
  constructor
  · rintro ⟨x, hx⟩
    rw [Finset.mem_filter] at hx
    exact ⟨x, Finset.mem_univ x, hx.2⟩
  · rintro ⟨x, -, rfl⟩
    exact ⟨x, by simp⟩

/-- Eta period two. -/
theorem eta_period_two (t : ℕ) (G : ℕ → ℕ) :
    (∑ i ∈ Finset.range (2 * t), G (i % 2)) = t * (G 0 + G 1) := by
  induction t with
  | zero => simp
  | succ n ih =>
      have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h0 : (2 * n) % 2 = 0 := by omega
      have h1 : (2 * n + 1) % 2 = 1 := by omega
      rw [h0, h1]
      ring

/-- Eta period two cardinality. -/
theorem eta_period_two_card (t : ℕ) (p : ℕ → Bool) :
    ((Finset.range (2 * t)).filter (fun i => p (i % 2) = true)).card
      = t * ((Finset.range 2).filter (fun i => p i = true)).card := by
  have key := eta_period_two t (fun i => if p i = true then 1 else 0)
  simp only [Finset.card_filter]
  rw [show (∑ i ∈ Finset.range 2, (if p i = true then 1 else 0))
        = (if p 0 = true then 1 else 0) + (if p 1 = true then 1 else 0) by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        ring]
  exact key

omit [DecidableEq ι] in
/-- Cauchy–schwarz sqrt. -/
theorem cs_sqrt (s : Finset ι) (η : ι → ℝ) (hη : ∀ c ∈ s, 0 ≤ η c) :
    (∑ c ∈ s, Real.sqrt (η c)) ^ 2 ≤ (s.card : ℝ) * ∑ c ∈ s, η c := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun c => Real.sqrt (η c))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have h2 : (∑ c ∈ s, Real.sqrt (η c) ^ 2) = ∑ c ∈ s, η c :=
    Finset.sum_congr rfl (fun c hc => by rw [Real.sq_sqrt (hη c hc)])
  rwa [h2] at h

/-- Pretty-good measurement upper bound one. -/
theorem pgm_le_one (S M Q k : ℝ) (hS : S ^ 2 ≤ k * M) (hk : k ≤ Q)
    (hQ : 0 < Q) (hM : 0 < M) :
    S ^ 2 / (Q * M) ≤ 1 := by
  rw [div_le_one (mul_pos hQ hM)]
  nlinarith [hS, hM]

/-- Gain identity. -/
theorem gain_eq (S M Q : ℝ) (hQ : Q ≠ 0) (hM : M ≠ 0) :
    S ^ 2 / (Q * M) = (1 / Q) * (S ^ 2 / M) := by
  field_simp

omit [DecidableEq ι] in
/-- Class diagonal upper bound. -/
theorem class_diagonal_le (s : Finset ι) (η f : ι → ℝ) (Q : ℝ)
    (hQ : 0 < Q) (hη : ∀ c ∈ s, 0 < η c)
    (hf : ∀ c ∈ s, f c ≤ 1 / (Q * η c)) :
    ∑ c ∈ s, f c * (η c) ^ 2 ≤ (∑ c ∈ s, η c) / Q := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun c hc => ?_
  have h1 : 0 < η c := hη c hc
  have h2 : f c * (η c) ^ 2 ≤ (1 / (Q * η c)) * (η c) ^ 2 :=
    mul_le_mul_of_nonneg_right (hf c hc) (by positivity)
  have h3 : (1 / (Q * η c)) * (η c) ^ 2 = η c / Q := by
    field_simp
  linarith [h2, h3.le, h3.ge]

omit [DecidableEq ι] in
/-- Class diagonal upper bound inverse. -/
theorem class_diagonal_le_inv (s : Finset ι) (η f : ι → ℝ) (Q M : ℝ)
    (hQ : 0 < Q) (hM : 0 < M) (hη : ∀ c ∈ s, 0 < η c)
    (hsum : (∑ c ∈ s, η c) = M)
    (hf : ∀ c ∈ s, f c ≤ 1 / (Q * η c)) :
    (∑ c ∈ s, f c * (η c) ^ 2) / M ≤ 1 / Q := by
  have h := class_diagonal_le s η f Q hQ hη hf
  rw [hsum] at h
  have hmul : (∑ c ∈ s, f c * (η c) ^ 2) * Q ≤ M := by
    have h1 : (∑ c ∈ s, f c * (η c) ^ 2) * Q ≤ (M / Q) * Q :=
      mul_le_mul_of_nonneg_right h (le_of_lt hQ)
    have h2 : (M / Q) * Q = M := by field_simp
    linarith [h1, h2.le, h2.ge]
  rw [div_le_div_iff₀ hM hQ]
  simpa using hmul

omit [DecidableEq ι] in
/-- Blind upper bound inverse. -/
theorem blind_le_inv (s : Finset ι) (η : ι → ℝ) (Q M : ℝ)
    (hQ : 0 < Q) (hM : 0 < M) (hη : ∀ c ∈ s, 0 ≤ η c)
    (hsum : (∑ c ∈ s, η c) = M) :
    (∑ c ∈ s, (1 / (Q * M)) * (η c) ^ 2) / M ≤ 1 / Q := by
  have hle : ∀ c ∈ s, η c ≤ M := by
    intro c hc
    rw [← hsum]
    exact Finset.single_le_sum (f := η) (fun i hi => hη i hi) hc
  have hpos : 0 < 1 / (Q * M) := by positivity
  have hbase : ∑ c ∈ s, (1 / (Q * M)) * (η c) ^ 2 ≤ (∑ c ∈ s, η c) / Q := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun c hc => ?_
    have h0 : 0 ≤ η c := hη c hc
    have h1 : η c ≤ M := hle c hc
    have h2 : (1 / (Q * M)) * (η c) ^ 2 ≤ (1 / (Q * M)) * (η c * M) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpos)
      nlinarith [h0, h1]
    have h3 : (1 / (Q * M)) * (η c * M) = η c / Q := by
      field_simp
    linarith [h2, h3.le, h3.ge]
  rw [hsum] at hbase
  have hmul : (∑ c ∈ s, (1 / (Q * M)) * (η c) ^ 2) * Q ≤ M := by
    have h1 := mul_le_mul_of_nonneg_right hbase (le_of_lt hQ)
    have h2 : (M / Q) * Q = M := by field_simp
    linarith [h1, h2.le, h2.ge]
  rw [div_le_div_iff₀ hM hQ]
  simpa using hmul

end Qatlib.Concepts.SemidirectHSP.FiberMass
