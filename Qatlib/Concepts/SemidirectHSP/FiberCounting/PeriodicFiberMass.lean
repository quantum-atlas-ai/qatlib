/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Tactic

/-!
# Fiber masses for periodic sums

Counts fibers with period two and derives normalized success expressions under
the stated parity and multiplicity assumptions.
-/

@[expose] public section

namespace Qatlib.Concepts.SemidirectHSP.PeriodicFiberMass

open Finset
open scoped BigOperators


variable {α ι : Type*} [Fintype α] [DecidableEq ι]

/-- Fiber mass. -/
theorem fiber_mass (f : α → ι) :
    (∑ y ∈ Finset.univ.image f, (Finset.univ.filter (fun x => f x = y)).card)
      = Fintype.card α := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset α))
    (t := (Finset.univ.image f : Finset ι)) (f := f) (by
      intro x _
      exact Finset.mem_image_of_mem f (Finset.mem_univ x))
  simpa using h.symm

/-- Cardinality filter mod. -/
theorem card_filter_mod (m q r : ℕ) (hq : 0 < q) (hqm : q ∣ m) (hr : r < q) :
    ((Finset.range m).filter (fun b => b % q = r)).card = m / q := by
  have key : ∀ b : ℕ, (b % q = r) ↔ (b ≡ r [MOD q]) := by
    intro b
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr]
  have hsame : Nat.count (fun b => b % q = r) m
      = Nat.count (fun b => b ≡ r [MOD q]) m := by
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    exact Finset.filter_congr (fun b _ => key b)
  have hcount : Nat.count (fun b => b % q = r) m = m / q := by
    rw [hsame, Nat.count_modEq_card (b := m) (r := q) (v := r) (hr := hq),
      Nat.mod_eq_of_lt hr, Nat.mod_eq_zero_of_dvd hqm]
    simp
  rw [← Nat.count_eq_card_filter_range]
  exact hcount

/-- Kappa multiplicity. -/
theorem kappa_multiplicity (m κ r : ℕ) (hκ : 0 < κ) (hκm : κ ∣ m) (hr : r < κ) :
    ((Finset.range m).filter (fun b => b % κ = r)).card = m / κ :=
  card_filter_mod m κ r hκ hκm hr

/-- Sum two multiplication period. -/
theorem sum_two_mul_period (t : ℕ) (g : Bool → ℕ) :
    (∑ b ∈ Finset.range (2 * t), g (b % 2 == 1)) = t * (g true + g false) := by
  induction t with
  | zero => simp
  | succ n ih =>
      have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h1 : (2 * n) % 2 = 0 := by omega
      have h0 : (2 * n + 1) % 2 = 1 := by omega
      rw [h1, h0]
      simp [Nat.add_mul]
      ring

/-- Sum parity pair. -/
theorem sum_parity_pair (t : ℕ) (F : Bool → Bool → ℕ) :
    (∑ b1 ∈ Finset.range (2 * t), ∑ b2 ∈ Finset.range (2 * t),
        F (b1 % 2 == 1) (b2 % 2 == 1))
      = t * t * (F true true + F true false + F false true + F false false) := by
  have hinner : ∀ b1 : ℕ,
      (∑ b2 ∈ Finset.range (2 * t), F (b1 % 2 == 1) (b2 % 2 == 1))
        = t * (F (b1 % 2 == 1) true + F (b1 % 2 == 1) false) := by
    intro b1
    exact sum_two_mul_period t (fun e => F (b1 % 2 == 1) e)
  rw [Finset.sum_congr rfl (fun b1 _ => hinner b1), ← Finset.mul_sum]
  have houter := sum_two_mul_period t
    (fun e1 => F e1 true + F e1 false)
  rw [houter]
  ring

/-- Fiber identity subsetsum two. -/
theorem fiber_eq_subsetsum_two (t c1 c2 w : ℕ) :
    (∑ b1 ∈ Finset.range (2 * t), ∑ b2 ∈ Finset.range (2 * t),
        (if (if b1 % 2 == 1 then c1 else 0) + (if b2 % 2 == 1 then c2 else 0) = w
          then (1 : ℕ) else 0))
      = t * t *
        ((if c1 + c2 = w then 1 else 0) + (if c1 = w then 1 else 0)
          + (if c2 = w then 1 else 0) + (if (0 : ℕ) = w then 1 else 0)) := by
  have h := sum_parity_pair t
    (fun e1 e2 => (if (if e1 then c1 else 0) + (if e2 then c2 else 0) = w then (1 : ℕ) else 0))
  simpa [Bool.not_eq_true] using h

/-- Order level. -/
theorem order_level {G : Type*} [Group G] [Finite G] (g : G) (p s t : ℕ) (hp : 0 < p)
    (hs : orderOf g = p ^ s) (hts : t ≤ s) :
    orderOf (g ^ (p ^ t)) = p ^ (s - t) := by
  rw [orderOf_pow, hs, Nat.gcd_eq_right (Nat.pow_dvd_pow p hts)]
  have h1 : p ^ (s - t) * p ^ t = p ^ s := pow_sub_mul_pow p hts
  rw [← h1]
  simpa [mul_comm] using Nat.mul_div_right (p ^ (s - t)) (pow_pos hp t)

/-- Order level top. -/
theorem order_level_top {G : Type*} [Group G] [Finite G] (g : G) (p s t : ℕ) (hp : 0 < p)
    (hs : orderOf g = p ^ s) (hst : s ≤ t) :
    orderOf (g ^ (p ^ t)) = 1 := by
  rw [orderOf_pow, hs, Nat.gcd_eq_left (Nat.pow_dvd_pow p hst),
    Nat.div_self (pow_pos hp s)]

/-- Pretty-good measurement identity inverse q addition. -/
theorem pgm_eq_invQ_add (S Q M : ℝ) (hQ : Q ≠ 0) (hM : M ≠ 0) :
    S ^ 2 / (Q * M) = 1 / Q + (S ^ 2 - M) / (Q * M) := by
  field_simp
  ring

/-- Flat seed core. -/
theorem flat_seed_core {ι : Type*} [Fintype ι] (η : ι → ℝ) (E : ℝ)
    (hη : ∀ c, 0 ≤ η c) (hE : ∀ c, η c ≤ E) (hEpos : 0 < E) :
    (∑ c, η c) ^ 2 ≤ E * (∑ c, Real.sqrt (η c)) ^ 2 := by
  have hterm : ∀ c, η c ≤ Real.sqrt E * Real.sqrt (η c) := by
    intro c
    calc η c = Real.sqrt (η c) * Real.sqrt (η c) := by
          rw [Real.mul_self_sqrt (hη c)]
      _ ≤ Real.sqrt E * Real.sqrt (η c) := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          exact Real.sqrt_le_sqrt (hE c)
  have hsum : (∑ c, η c) ≤ Real.sqrt E * (∑ c, Real.sqrt (η c)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun c _ => hterm c)
  have h1 : 0 ≤ (∑ c, η c) := Finset.sum_nonneg (fun c _ => hη c)
  have h2 : 0 ≤ (∑ c, Real.sqrt (η c)) :=
    Finset.sum_nonneg (fun c _ => Real.sqrt_nonneg _)
  have h3 : 0 ≤ Real.sqrt E := Real.sqrt_nonneg E
  nlinarith [hsum, h1, h2, h3, Real.sq_sqrt hEpos.le]

/-- Rank one cauchy–schwarz. -/
theorem rank_one_cs {ι : Type*} [Fintype ι] (a η : ι → ℝ) (Q : ℝ)
    (hη : ∀ c, 0 ≤ η c) (hQ : 0 < Q)
    (ha0 : ∀ c, 0 ≤ a c) (ha : ∀ c, a c * Real.sqrt (η c) ≤ 1 / Real.sqrt Q) :
    (∑ c, a c * η c) ^ 2 ≤ (1 / Q) * (∑ c, Real.sqrt (η c)) ^ 2 := by
  have hterm : ∀ c, a c * η c ≤ (1 / Real.sqrt Q) * Real.sqrt (η c) := by
    intro c
    have : a c * η c = (a c * Real.sqrt (η c)) * Real.sqrt (η c) := by
      rw [mul_assoc, Real.mul_self_sqrt (hη c)]
    rw [this]
    exact mul_le_mul_of_nonneg_right (ha c) (Real.sqrt_nonneg _)
  have hsum : (∑ c, a c * η c) ≤ (1 / Real.sqrt Q) * (∑ c, Real.sqrt (η c)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun c _ => hterm c)
  have h2 : 0 ≤ (∑ c, Real.sqrt (η c)) :=
    Finset.sum_nonneg (fun c _ => Real.sqrt_nonneg _)
  have hQ' : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsq : (1 / Real.sqrt Q) ^ 2 = 1 / Q := by
    rw [div_pow, one_pow, Real.sq_sqrt hQ.le]
  have h1 : 0 ≤ ∑ c, a c * η c :=
    Finset.sum_nonneg (fun c _ => mul_nonneg (ha0 c) (hη c))
  have hc : (0 : ℝ) ≤ 1 / Real.sqrt Q := by positivity
  have hcY : 0 ≤ (1 / Real.sqrt Q) * (∑ c, Real.sqrt (η c)) := mul_nonneg hc h2
  nlinarith [mul_nonneg h1 (sub_nonneg.mpr hsum), mul_nonneg hcY (sub_nonneg.mpr hsum), hsq]

/-- Gain mono addition. -/
theorem gain_mono_add (A v : ℝ) (hA : 0 ≤ A) (hv : 0 ≤ v) :
    A ^ 2 - v ^ 2 ≤ (A + v) ^ 2 - v ^ 2 := by
  nlinarith

end Qatlib.Concepts.SemidirectHSP.PeriodicFiberMass
