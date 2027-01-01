/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Polynomials.Evaluation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Why value matching prevents every nontrivial insertion algorithm
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Polynomials

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset Polynomial

variable {n k j : ℕ}


variable [NeZero n]

theorem determines (P Q : Polynomial ℂ) (hP : P.natDegree < n) (hQ : Q.natDegree < n)
    (t : ℕ) (h : ∀ z : ℂ, z ^ n = (-1:ℂ)^t → P.eval z = Q.eval z) : P = Q := by
  have hv : read n P = read n Q := by
    apply Momentum.injective t
    ext i : 1
    rw [Momentum.encode, Momentum.encode]
    split
    next hi =>
      let z := tiMomentumRoot n i
      have hz : z ≠ 0 := Momentum.root_ne i
      have he := h z⁻¹ (inverse_root (ti_momentum_root_active n t i hi))
      rw [← assemble_read P hP, ← assemble_read Q hQ, evaluation _ _ (inv_ne_zero hz),
        evaluation _ _ (inv_ne_zero hz), inv_inv] at he
      exact congrArg (fun u : ℂ => (sqrt n:ℂ)⁻¹ * u)
        (mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hz)) he)
    next => rfl
  rw [← assemble_read P hP, hv, assemble_read Q hQ]

theorem value_matched (n k : ℕ) [NeZero n] : ValueMatchedSeqExists n k ↔ n = 1 := by
  constructor
  · rintro ⟨P, hd, h₀, hk, hm⟩
    have hn := NeZero.pos n
    have he (t : ℕ) (ht : t ≤ k) : P t = P 0 := by
      induction t with
      | zero => rfl
      | succ t ih =>
        refine Eq.trans (b := P t) ?_ (ih (by omega))
        exact determines _ _ (n := n) (by have := hd _ ht; omega)
          (by have := hd t (by omega); omega) (t+1) (hm _ (by omega) ht)
    apply (polyseq_zero_queries n hn).mp
    exact ⟨P, fun t ht => hd t (by omega), h₀, (he k le_rfl).symm.trans hk,
      fun t hl hu => by omega⟩
  · rintro rfl
    exact ⟨fun _ => 1, fun _ _ => by simp, by simp [P0poly], by simp,
      fun _ _ _ _ _ => rfl⟩

/-- The corrected condition admits the exact six-position algorithm while
pointwise value matching would rule it out. -/
theorem separation : PolySeqExists 6 2 ∧ ¬ ValueMatchedSeqExists 6 2 :=
  ⟨(equivalence 6 2).mp Momentum.six, fun h => (by decide : 6 ≠ 1) ((value_matched 6 2).mp h)⟩

end Qatlib.Papers.OrderedInsert99.MainResults.Polynomials
