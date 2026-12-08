/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Tactic

/-!
# Fourier identities for collision bounds

Constructs finite cyclic characters and applies orthogonality to transform a
convolution sum used in collision bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace Qatlib.Concepts.SemidirectHSP.FourierCollisions

open Finset
open scoped ComplexConjugate

/-- Chi q. -/
def chiQ {q : ℕ} [NeZero q] (u s : ZMod q) : ℂ := ZMod.stdAddChar (u * s)

/-- Chi q zero. -/
@[simp] lemma chiQ_zero {q : ℕ} [NeZero q] (u : ZMod q) : chiQ u 0 = 1 := by
  simp [chiQ]

/-- Chi q zero left. -/
@[simp] lemma chiQ_zero_left {q : ℕ} [NeZero q] (s : ZMod q) : chiQ 0 s = 1 := by
  simp [chiQ]

/-- Chi q one. -/
@[simp] lemma chiQ_one {q : ℕ} [NeZero q] (u : ZMod q) : chiQ u 1 = ZMod.stdAddChar u := by
  simp [chiQ]

/-- Chi q addition. -/
lemma chiQ_add {q : ℕ} [NeZero q] (u s t : ZMod q) :
    chiQ u (s + t) = chiQ u s * chiQ u t := by
  simp only [chiQ, mul_add, AddChar.map_add_eq_mul]

/-- Chi q neg. -/
lemma chiQ_neg {q : ℕ} [NeZero q] (u s : ZMod q) : chiQ u (-s) = (chiQ u s)⁻¹ := by
  simp only [chiQ, mul_neg, AddChar.map_neg_eq_inv]

/-- Chi q conjugate. -/
lemma chiQ_conj {q : ℕ} [NeZero q] (u s : ZMod q) :
    conj (chiQ u s) = chiQ u (-s) := by
  have hcoe : chiQ u s = (((ZMod.toCircle (u * s) : Circle)) : ℂ) := rfl
  have h2 : chiQ u (-s) = (((ZMod.toCircle (u * s))⁻¹ : Circle) : ℂ) := by
    show ZMod.stdAddChar (u * (-s)) = _
    rw [show u * (-s) = -(u * s) by ring, AddChar.map_neg_eq_inv]
    rfl
  rw [h2, hcoe, ← Circle.coe_inv_eq_conj]

/-- Chi q multiplication conjugate. -/
lemma chiQ_mul_conj {q : ℕ} [NeZero q] (u v s : ZMod q) :
    chiQ u s * conj (chiQ v s) = chiQ (u - v) s := by
  have h1 : chiQ u s * conj (chiQ v s) = chiQ u s / chiQ v s := by
    rw [chiQ_conj, chiQ_neg, div_eq_mul_inv]
  rw [h1, chiQ, chiQ, chiQ, ← AddChar.map_sub_eq_div]
  congr 1
  ring

/-- Horth zmod. -/
theorem horth_zmod {q : ℕ} [NeZero q] (u v : ZMod q) :
    (∑ s : ZMod q, chiQ u s * conj (chiQ v s))
      = if u = v then ((q : ℕ) : ℂ) else 0 := by
  classical
  rw [Finset.sum_congr rfl (fun s (_ : s ∈ Finset.univ) => chiQ_mul_conj u v s)]
  let φ : AddChar (ZMod q) ℂ :=
    { toFun := fun s => chiQ (u - v) s
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun s t => chiQ_add (u - v) s t }
  have hval : ∑ s : ZMod q, chiQ (u - v) s = ∑ s : ZMod q, φ s := rfl
  rw [hval, AddChar.sum_eq_ite φ]
  by_cases huv : u = v
  · have hφ : φ = 0 := by
      ext s
      have hc : u - v = 0 := by simp [huv]
      simp [φ, hc]
    rw [ite_eq_left hφ, ite_eq_left huv, ZMod.card]
  · have hne : φ ≠ 0 := by
      intro h0
      have h1 : chiQ (u - v) 1 = 1 := by
        have := DFunLike.congr_fun h0 (1 : ZMod q)
        simpa [φ] using this
      have h2 : ZMod.stdAddChar (u - v) = 1 := by simpa [chiQ] using h1
      have hc0 : u - v = 0 := by
        apply ZMod.injective_stdAddChar (N := q)
        rw [AddChar.map_zero_eq_one]
        exact h2
      exact huv (sub_eq_zero.mp hc0)
    rw [ite_eq_right hne, ite_eq_right huv]

/-- Chi2. -/
def chi2 {q1 q2 : ℕ} [NeZero q1] [NeZero q2]
    (u s : ZMod q1 × ZMod q2) : ℂ := chiQ u.1 s.1 * chiQ u.2 s.2

/-- Chi2 zero. -/
lemma chi2_zero {q1 q2 : ℕ} [NeZero q1] [NeZero q2] (u : ZMod q1 × ZMod q2) :
    chi2 u 0 = 1 := by
  simp [chi2]

/-- Chi2 zero left. -/
@[simp] lemma chi2_zero_left {q1 q2 : ℕ} [NeZero q1] [NeZero q2]
    (s : ZMod q1 × ZMod q2) : chi2 0 s = 1 := by
  simp [chi2]

/-- Chi2 fst. -/
@[simp] lemma chi2_fst {q1 q2 : ℕ} [NeZero q1] [NeZero q2] (u : ZMod q1 × ZMod q2) :
    chi2 u (1, 0) = ZMod.stdAddChar u.1 := by simp [chi2]

/-- Chi2 snd. -/
@[simp] lemma chi2_snd {q1 q2 : ℕ} [NeZero q1] [NeZero q2] (u : ZMod q1 × ZMod q2) :
    chi2 u (0, 1) = ZMod.stdAddChar u.2 := by simp [chi2]

/-- Chi2 addition. -/
lemma chi2_add {q1 q2 : ℕ} [NeZero q1] [NeZero q2] (u s t : ZMod q1 × ZMod q2) :
    chi2 u (s + t) = chi2 u s * chi2 u t := by
  simp only [chi2, Prod.add_def, chiQ_add]
  ring

/-- Chi2 multiplication conjugate. -/
lemma chi2_mul_conj {q1 q2 : ℕ} [NeZero q1] [NeZero q2] (u v s : ZMod q1 × ZMod q2) :
    chi2 u s * conj (chi2 v s) = chi2 (u - v) s := by
  simp only [chi2, Prod.sub_def, map_mul]
  rw [show chiQ u.1 s.1 * chiQ u.2 s.2 * (conj (chiQ v.1 s.1) * conj (chiQ v.2 s.2))
      = (chiQ u.1 s.1 * conj (chiQ v.1 s.1)) * (chiQ u.2 s.2 * conj (chiQ v.2 s.2))
      by ring, chiQ_mul_conj, chiQ_mul_conj]

/-- Horth2. -/
theorem horth2 {q1 q2 : ℕ} [NeZero q1] [NeZero q2] (u v : ZMod q1 × ZMod q2) :
    (∑ s : ZMod q1 × ZMod q2, chi2 u s * conj (chi2 v s))
      = if u = v then (((q1 * q2 : ℕ)) : ℂ) else 0 := by
  classical
  rw [Finset.sum_congr rfl (fun s (_ : s ∈ Finset.univ) => chi2_mul_conj u v s)]
  let φ : AddChar (ZMod q1 × ZMod q2) ℂ :=
    { toFun := fun s => chi2 (u - v) s
      map_zero_eq_one' := chi2_zero (u - v)
      map_add_eq_mul' := fun s t => chi2_add (u - v) s t }
  have hval : (∑ s : ZMod q1 × ZMod q2, chi2 (u - v) s)
      = ∑ s : ZMod q1 × ZMod q2, φ s := rfl
  rw [hval, AddChar.sum_eq_ite φ]
  by_cases huv : u = v
  · have hφ : φ = 0 := by
      ext s
      have hc : u - v = 0 := by simp [huv]
      simp [φ, hc]
    rw [ite_eq_left hφ, ite_eq_left huv]
    simp [Fintype.card_prod]
  · have hne : φ ≠ 0 := by
      intro h0
      have hA : (u - v).1 = 0 := by
        have h1 : chi2 (u - v) (1, 0) = 1 := by
          have := DFunLike.congr_fun h0 ((1, 0) : ZMod q1 × ZMod q2)
          simpa [φ] using this
        have h2 : ZMod.stdAddChar (u - v).1 = 1 := by simpa using h1
        apply ZMod.injective_stdAddChar (N := q1)
        rw [AddChar.map_zero_eq_one]
        exact h2
      have hB : (u - v).2 = 0 := by
        have h1 : chi2 (u - v) (0, 1) = 1 := by
          have := DFunLike.congr_fun h0 ((0, 1) : ZMod q1 × ZMod q2)
          simpa [φ] using this
        have h2 : ZMod.stdAddChar (u - v).2 = 1 := by simpa using h1
        apply ZMod.injective_stdAddChar (N := q2)
        rw [AddChar.map_zero_eq_one]
        exact h2
      have hz : u - v = 0 := Prod.ext hA hB
      exact huv (sub_eq_zero.mp hz)
    rw [ite_eq_right hne, ite_eq_right huv]

/-- Conv. -/
def conv {G : Type*} [AddCommMonoid G] [Fintype G] [DecidableEq G]
    (μ : G → ℂ) (k : ℕ) (s : G) : ℂ :=
  ∑ a : Fin k → G, if (∑ r, a r) = s then ∏ r, μ (a r) else 0

/-- Conv fourier. -/
theorem conv_fourier {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ψ : AddChar G ℂ) (μ : G → ℂ) (k : ℕ) :
    (∑ s : G, conv μ k s * ψ s) = (∑ a : G, μ a * ψ a) ^ k := by
  classical
  have key : ∀ (t : Finset (Fin k)) (a : Fin k → G),
      ψ (∑ r ∈ t, a r) = ∏ r ∈ t, ψ (a r) := by
    intro t
    induction t using Finset.induction with
    | empty => intro a; simp
    | insert i t hi ih =>
        intro a
        rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]
  have hstep : ∀ s : G, conv μ k s * ψ s
      = ∑ a : Fin k → G, (if (∑ r, a r) = s then (∏ r, μ (a r)) * ψ s else 0) := by
    intro s
    rw [conv, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a _ => by rw [ite_mul, zero_mul])
  rw [Finset.sum_congr rfl (fun s (_ : s ∈ Finset.univ) => hstep s), Finset.sum_comm]
  have hinner : ∀ a : Fin k → G,
      (∑ s : G, (if (∑ r, a r) = s then (∏ r, μ (a r)) * ψ s else 0))
        = (∏ r, μ (a r)) * ψ (∑ r, a r) := by
    intro a
    rw [Finset.sum_ite_eq Finset.univ (∑ r, a r)
        (fun s => (∏ r, μ (a r)) * ψ s), ite_eq_left (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => hinner a)]
  have hprod : ∀ a : Fin k → G,
      (∏ r, μ (a r)) * ψ (∑ r, a r) = ∏ r, (μ (a r) * ψ (a r)) := by
    intro a
    rw [key Finset.univ a, Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => hprod a)]
  exact (Fintype.sum_pow (ι := G) (fun a => μ a * ψ a) k).symm

section Sandwich

/-- One subtraction upper bound div. -/
theorem one_sub_le_div {P t : ℝ} (ht : 0 ≤ t) (hP : 1 / (1 + t) ≤ P) :
    1 - P ≤ t / (1 + t) := by
  have h1t : 0 < 1 + t := by linarith
  have h : 1 - 1 / (1 + t) = t / (1 + t) := by
    field_simp
    ring
  linarith

/-- Div one addition mono. -/
theorem div_one_add_mono {t t' : ℝ} (ht : 0 ≤ t) (h : t ≤ t') :
    t / (1 + t) ≤ t' / (1 + t') := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 1 + t' := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- Sum pow upper bound multiplication sum. -/
theorem sum_pow_le_mul_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) {a : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hf0 : ∀ u ∈ s, 0 ≤ f u) (hfa : ∀ u ∈ s, f u ≤ a) :
    ∑ u ∈ s, f u ^ n ≤ a ^ (n - 1) * ∑ u ∈ s, f u := by
  have hkey : ∀ u ∈ s, f u ^ n = f u * f u ^ (n - 1) := by
    intro u hu
    rcases n with _ | k
    · omega
    · rw [pow_succ, Nat.succ_sub_one, mul_comm]
  calc ∑ u ∈ s, f u ^ n = ∑ u ∈ s, f u * f u ^ (n - 1) := Finset.sum_congr rfl hkey
    _ ≤ ∑ u ∈ s, f u * a ^ (n - 1) := by
        refine Finset.sum_le_sum ?_
        intro u hu
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf0 u hu) (hfa u hu) _) (hf0 u hu)
    _ = a ^ (n - 1) * ∑ u ∈ s, f u := by
        rw [← Finset.sum_mul]
        ring

/-- Sum upper bound cardinality multiplication. -/
theorem sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ) {a : ℝ}
    (hfa : ∀ u ∈ s, f u ≤ a) :
    ∑ u ∈ s, f u ≤ (s.card : ℝ) * a := by
  calc ∑ u ∈ s, f u ≤ ∑ _u ∈ s, a := Finset.sum_le_sum hfa
    _ = (s.card : ℝ) * a := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Sandwich sharp. -/
theorem sandwich_sharp {ι : Type*} (s : Finset ι) (ρ : ι → ℝ) {ā P : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hρ0 : ∀ u ∈ s, 0 ≤ ρ u) (hρā : ∀ u ∈ s, ρ u ≤ ā)
    (hP : 1 / (1 + ∑ u ∈ s, ρ u ^ N) ≤ P) :
    1 - P ≤ (ā ^ (N - 1) * ∑ u ∈ s, ρ u) / (1 + ā ^ (N - 1) * ∑ u ∈ s, ρ u) := by
  have hsum : ∑ u ∈ s, ρ u ^ N ≤ ā ^ (N - 1) * ∑ u ∈ s, ρ u :=
    sum_pow_le_mul_sum s ρ hN hρ0 hρā
  have h0 : (0 : ℝ) ≤ ∑ u ∈ s, ρ u ^ N :=
    Finset.sum_nonneg (fun u hu => pow_nonneg (hρ0 u hu) N)
  calc 1 - P ≤ (∑ u ∈ s, ρ u ^ N) / (1 + ∑ u ∈ s, ρ u ^ N) := one_sub_le_div h0 hP
    _ ≤ (ā ^ (N - 1) * ∑ u ∈ s, ρ u) / (1 + ā ^ (N - 1) * ∑ u ∈ s, ρ u) :=
        div_one_add_mono h0 hsum

/-- Sandwich sharp q. -/
theorem sandwich_sharp_Q {ι : Type*} (s : Finset ι) (ρ : ι → ℝ) {ā P : ℝ} {N : ℕ}
    (hā : 0 ≤ ā) (hN : 1 ≤ N) (hρ0 : ∀ u ∈ s, 0 ≤ ρ u) (hρā : ∀ u ∈ s, ρ u ≤ ā)
    (hP : 1 / (1 + ∑ u ∈ s, ρ u ^ N) ≤ P) :
    1 - P ≤ ((s.card : ℝ) * ā ^ N) / (1 + (s.card : ℝ) * ā ^ N) := by
  have hsum : ∑ u ∈ s, ρ u ^ N ≤ ā ^ (N - 1) * ∑ u ∈ s, ρ u :=
    sum_pow_le_mul_sum s ρ hN hρ0 hρā
  have hmass : ∑ u ∈ s, ρ u ≤ (s.card : ℝ) * ā := sum_le_card_mul s ρ hρā
  have hpowN : ā ^ N = ā ^ (N - 1) * ā := by
    rw [← pow_succ, Nat.sub_add_cancel hN]
  have haN : ā ^ (N - 1) * ∑ u ∈ s, ρ u ≤ (s.card : ℝ) * ā ^ N := by
    rw [hpowN]
    calc ā ^ (N - 1) * ∑ u ∈ s, ρ u ≤ ā ^ (N - 1) * ((s.card : ℝ) * ā) :=
          mul_le_mul_of_nonneg_left hmass (pow_nonneg hā (N - 1))
      _ = (s.card : ℝ) * (ā ^ (N - 1) * ā) := by ring
  have h0 : (0 : ℝ) ≤ ∑ u ∈ s, ρ u ^ N :=
    Finset.sum_nonneg (fun u hu => pow_nonneg (hρ0 u hu) N)
  calc 1 - P ≤ (∑ u ∈ s, ρ u ^ N) / (1 + ∑ u ∈ s, ρ u ^ N) := one_sub_le_div h0 hP
    _ ≤ ((s.card : ℝ) * ā ^ N) / (1 + (s.card : ℝ) * ā ^ N) :=
        div_one_add_mono h0 (le_trans hsum haN)

end Sandwich

section Flat

/-- Flat fail identity. -/
theorem flat_fail_eq {Q : ℝ} (hQ : Q ≠ 0) :
    1 - (2 / Q - 1 / Q ^ 2) = (1 - 1 / Q) ^ 2 := by
  field_simp
  ring

/-- Flat fail gt half. -/
theorem flat_fail_gt_half {Q : ℝ} (hQ : 4 ≤ Q) :
    (1 : ℝ) / 2 < 1 - (2 / Q - 1 / Q ^ 2) := by
  have hQ0 : Q ≠ 0 := by linarith
  rw [flat_fail_eq hQ0]
  have h1 : 1 / Q ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  nlinarith [sq_nonneg (1 - 1 / Q)]

/-- Q not removable. -/
theorem q_not_removable (C : ℝ) (hC : C < 2) :
    ∃ Q : ℝ, 4 ≤ Q ∧ C * (1 / 2) < 1 - (2 / Q - 1 / Q ^ 2) := by
  have hd : 0 < 1 - C / 2 := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (y := (2 : ℝ)) (2 / (1 - C / 2)) (by norm_num)
  have hQ4 : (4 : ℝ) ≤ 2 ^ (k + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨2 ^ (k + 2), hQ4, ?_⟩
  have hQ0 : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
  rw [flat_fail_eq hQ0]
  have hmono : (2 : ℝ) ^ k ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hbig : 2 / (1 - C / 2) < 2 ^ (k + 2) := lt_of_lt_of_le hk hmono
  have h2d : 0 < 2 / (1 - C / 2) := by positivity
  have hinv : 1 / 2 ^ (k + 2) < 1 / (2 / (1 - C / 2)) := one_div_lt_one_div_of_lt h2d hbig
  have hsimp : 1 / (2 / (1 - C / 2)) = (1 - C / 2) / 2 := by
    field_simp
  rw [hsimp] at hinv
  have hxpos : (0 : ℝ) < 1 / 2 ^ (k + 2) := by positivity
  have hfin : C / 2 < (1 - 1 / 2 ^ (k + 2)) ^ 2 := by
    nlinarith [hinv, hxpos, sq_nonneg (1 / (2 : ℝ) ^ (k + 2))]
  linarith

/-- Flat support bound. -/
theorem flat_support_bound {Q : ℝ} {N : ℕ} (hQ : 2 ^ (N + 1) ≤ Q) :
    (1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ N / Q := by
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have hQpos : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQ
  have h2 : (2 : ℝ) ^ N / Q ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hQpos (by norm_num)]
    have hp : (2 : ℝ) ^ (N + 1) = 2 ^ N * 2 := pow_succ _ _
    nlinarith [hQ, hp]
  linarith

/-- Guess false. -/
theorem guess_false (N : ℕ) :
    (1 / 2 : ℝ) ^ (N + 1) < (1 / 2) ^ N := by
  have hpos : (0 : ℝ) < (1 / 2) ^ N := by positivity
  have h : (1 / 2 : ℝ) ^ (N + 1) = (1 / 2) ^ N * (1 / 2) := pow_succ _ _
  rw [h]
  nlinarith

end Flat

end Qatlib.Concepts.SemidirectHSP.FourierCollisions
