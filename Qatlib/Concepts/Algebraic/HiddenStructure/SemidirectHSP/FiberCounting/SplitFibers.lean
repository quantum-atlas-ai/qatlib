/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic

/-!
# Split fibers and binary count estimates

Expresses a product fiber count as a sum over the first coordinate and develops
binary and modular specializations.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Concepts.SemidirectHSP.SplitFibers

/-- Choose two the successor index. -/
theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  ring

/-- Choose two addition. -/
theorem choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, choose_two_succ, choose_two_succ, ih]
    ring

section FiberSplit

variable {α β γ : Type*}

/-- Reindex the fiber by pairing an admissible index with an element of its slice. -/
def fiberEquiv (f : α → β → γ) (c : γ) :
    (Σ a : α, {b : β // f a b = c}) ≃ {p : α × β // f p.1 p.2 = c} where
  toFun x := ⟨(x.1, x.2.1), x.2.2⟩
  invFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  left_inv x := by rcases x with ⟨a, b, h⟩; rfl
  right_inv p := by rcases p with ⟨⟨a, b⟩, h⟩; rfl

/-- Count a product fiber by summing the slice cardinalities over the first coordinate. -/
theorem fiber_split [Fintype α] [Fintype β] [DecidableEq γ] (f : α → β → γ) (c : γ) :
    Fintype.card {p : α × β // f p.1 p.2 = c}
      = ∑ a : α, Fintype.card {b : β // f a b = c} := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (fiberEquiv f c).symm

end FiberSplit

section Binary

variable {R : Type*} [CommSemiring R]

/-- Sum binary. -/
theorem sum_binary {n : ℕ} (x : Fin n → R) (M : ℕ → R)
    (h0 : M 0 = 0) (h1 : M 1 = 1) (b : Fin n → Fin 2) :
    ∑ r, x r * M (b r) = ∑ r ∈ (Finset.univ.filter fun r => b r = 1), x r := by
  have hterm : ∀ r : Fin n, x r * M (b r) = if b r = 1 then x r else 0 := by
    intro r
    have hb : (b r : ℕ) = 0 ∨ (b r : ℕ) = 1 := by
      have := (b r).isLt
      omega
    rcases hb with h | h
    · have hz : b r = 0 := Fin.ext (by simpa using h)
      simp [hz, h0]
    · have ho : b r = 1 := Fin.ext (by simpa using h)
      simp [ho, h1]
  simp only [hterm]
  rw [← Finset.sum_filter]

/-- Sum binary equivalence. -/
theorem sum_binary_iff {n : ℕ} (x : Fin n → R) (M : ℕ → R)
    (h0 : M 0 = 0) (h1 : M 1 = 1) (b : Fin n → Fin 2) (w : R) :
    (∑ r, x r * M (b r) = w)
      ↔ (∑ r ∈ (Finset.univ.filter fun r => b r = 1), x r = w) := by
  rw [sum_binary x M h0 h1 b]

end Binary

/-- Box lt mod. -/
theorem box_lt_mod {p a k j : ℕ} (hp : 1 < p) (hk : k < a) (hj : j ≤ k) :
    p ^ (k - j) < p ^ (a - j) := by
  apply Nat.pow_lt_pow_right hp
  omega

/-- Deficit invariant. -/
theorem deficit_invariant {a k F : ℕ} (hF : F ≤ k) (_hF' : F ≤ a) :
    (a - F) - (k - F) = a - k := by
  omega

/-- Ratio invariant. -/
theorem ratio_invariant {p a k j : ℕ} (hj : j ≤ k) (hk : k ≤ a) :
    p ^ (a - j) = p ^ (a - k) * p ^ (k - j) := by
  rw [← Nat.pow_add]
  congr 1
  omega

/-- Collapse equivalence. -/
theorem collapse_iff {p a k j : ℕ} (hp : 1 < p) (hj : j ≤ k) (hk : k ≤ a) :
    p ^ (a - j) ≤ p ^ (k - j) ↔ a ≤ k := by
  constructor
  · intro h
    by_contra hlt
    have hlt' : k < a := by omega
    have hltm : k - j < a - j := by omega
    have := Nat.pow_lt_pow_right hp hltm
    omega
  · intro h
    have : a = k := le_antisymm h hk
    simp [this]

section Pstar

/-- Sum sqrt square upper bound. -/
theorem sum_sqrt_sq_le {ι : Type*} (s : Finset ι) (η : ι → ℕ) :
    (∑ i ∈ s, Real.sqrt (η i)) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (η i : ℝ) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) s
    (fun i => Real.sqrt (η i)) (fun _ => (1 : ℝ))
  have e1 : (∑ i ∈ s, Real.sqrt (η i) * 1) = ∑ i ∈ s, Real.sqrt (η i) := by simp
  have e2 : (∑ i ∈ s, Real.sqrt (η i) ^ 2) = ∑ i ∈ s, (η i : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have e3 : (∑ i ∈ s, (1 : ℝ) ^ 2) = (s.card : ℝ) := by simp
  rw [e1, e2, e3] at h
  simpa [mul_comm] using h

/-- Pstar upper bound. -/
theorem Pstar_le {ι : Type*} (s : Finset ι) (η : ι → ℕ) (Q N : ℝ)
    (hQ : 0 < Q) (hN : 0 < N) (hmass : (∑ i ∈ s, (η i : ℝ)) ≤ N) :
    (∑ i ∈ s, Real.sqrt (η i)) ^ 2 / (Q * N) ≤ (s.card : ℝ) / Q := by
  have hQN : (0 : ℝ) < Q * N := by positivity
  rw [div_le_iff₀ hQN]
  have h := sum_sqrt_sq_le s η
  have hcard : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
  have he : ((s.card : ℝ) / Q) * (Q * N) = (s.card : ℝ) * N := by
    field_simp
  rw [he]
  exact le_trans h (mul_le_mul_of_nonneg_left hmass hcard)

/-- Pstar identity of const. -/
theorem Pstar_eq_of_const {ι : Type*} (s : Finset ι) (η : ι → ℕ) (N : ℕ)
    (hconst : ∀ i ∈ s, η i = N) :
    (∑ i ∈ s, Real.sqrt (η i)) ^ 2 = (s.card : ℝ) * ∑ i ∈ s, (η i : ℝ) := by
  have h1 : ∀ i ∈ s, Real.sqrt (η i) = Real.sqrt (N : ℝ) := by
    intro i hi
    rw [hconst i hi]
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg N)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun i hi => by rw [hconst i hi]), Finset.sum_const, nsmul_eq_mul]
  have hsq2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := by
    rw [pow_two]
    exact hsq
  rw [mul_pow, hsq2]
  ring

end Pstar

end Qatlib.Concepts.SemidirectHSP.SplitFibers
