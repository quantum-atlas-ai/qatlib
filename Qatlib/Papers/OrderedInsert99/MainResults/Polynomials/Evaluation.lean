/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Polynomials.Coordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reversing powers preserves the alternating-root magnitude constraints
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Polynomials

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset Polynomial

variable {n k j : ℕ}


theorem reversed (i : Fin n) (z : ℂ) (hz : z ≠ 0) :
    z^i.rev.val = z^(n-1) * (z⁻¹)^i.val := by
  have he : n-1 = i.rev.val + i.val := by
    change n-1 = (n - (i.val+1)) + i.val
    omega
  rw [he, pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]

theorem evaluation (v : Fin n → ℂ) (z : ℂ) (hz : z ≠ 0) :
    (assemble v).eval z = z^(n-1) * tiPolyEval v z⁻¹ := by
  rw [reorder, eval_finsetSum, tiPolyEval, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, eval_pow, eval_X, reversed i z hz]
  ring

theorem inverse_root {z : ℂ} (h : z^n = (-1:ℂ)^k) : (z⁻¹)^n = (-1:ℂ)^k := by
  rw [inv_pow, h, ← inv_pow]
  simp

theorem modulus (v : Fin n → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(assemble v).eval z‖ = ‖tiPolyEval v z⁻¹‖ := by
  have h : z ≠ 0 := by rintro rfl; simp at hz
  rw [evaluation v z h, norm_mul, norm_pow, hz, one_pow, one_mul]

theorem to_source [NeZero n] (h : Momentum.History n k) : PolySeqExists n k := by
  obtain ⟨a, h₀, hk, hm⟩ := h
  refine ⟨fun t => assemble (a t), fun t _ => degree_bound _, ?_, ?_, ?_⟩
  · dsimp only
    rw [h₀, dirichlet]
  · dsimp only
    rw [hk, terminal]
  · intro t ht hu z hz
    have hn := norm_eq_one_of_twisted_root (NeZero.pos n) t hz
    cases t with
    | zero => omega
    | succ t =>
      simp only [Nat.add_sub_cancel, modulus _ hn]
      exact hm t hu _ (inverse_root hz)

theorem from_source [NeZero n] (h : PolySeqExists n k) : Momentum.History n k := by
  obtain ⟨P, hd, h₀, hk, hm⟩ := h
  have hn := NeZero.pos n
  have hr (t : ℕ) (ht : t ≤ k) :
      assemble (read n (P t)) = P t := assemble_read _ (by have := hd t ht; omega)
  refine ⟨fun t => read n (P t), ?_, ?_, ?_⟩
  · dsimp only
    rw [h₀, ← dirichlet, read_assemble]
  · dsimp only
    rw [hk, ← terminal n, read_assemble]
  · intro t ht z hz
    have hi := hm (t+1) (by omega) ht z⁻¹ (inverse_root hz)
    have he := norm_eq_one_of_twisted_root hn _ (inverse_root hz)
    rw [Nat.add_sub_cancel, ← hr (t+1) ht, ← hr t ht.le, modulus _ he, modulus _ he,
      inv_inv] at hi
    exact hi

/-- The original momentum recurrence is equivalent to the actual bounded-degree
polynomials with the absolute-value constraint (4.10) and endpoints (4.11), (4.13). -/
theorem equivalence (n k : ℕ) [NeZero n] :
    ExactInvariantAlgorithm n k ↔ PolySeqExists n k :=
  (Momentum.history_iff n k).trans ⟨to_source, from_source⟩

end Qatlib.Papers.OrderedInsert99.MainResults.Polynomials
