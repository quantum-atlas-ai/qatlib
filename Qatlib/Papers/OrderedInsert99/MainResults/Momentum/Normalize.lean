/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Momentum.Phases
public import Qatlib.Papers.OrderedInsert99.MainResults.ExactInsertion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalization follows from matching on alternating grids
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Momentum

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)

variable {n k j : ℕ}


variable [NeZero n]

theorem normalization (a : ℕ → Fin n → ℂ) (h₀ : a 0 = tiDirichletVec n)
    (hm : ∀ t < k, ∀ z : ℂ, z^n = (-1:ℂ)^(t+1) →
      ‖tiPolyEval (a (t+1)) z‖ = ‖tiPolyEval (a t) z‖)
    (t : ℕ) (ht : t ≤ k) : ∑ i, Complex.normSq (a t i) = 1 := by
  rw [← parseval t, ← trajectory a h₀ hm t ht, psi_norm]

theorem to_program (h : History n k) : tiPolyConditions n k 0 := by
  obtain ⟨a, h₀, hk, hm⟩ := h
  refine ⟨a, h₀, fun t ht => normalization a h₀ hm t (mem_Icc.mp ht).2,
    normalization a h₀ hm 0 (Nat.zero_le _), ?_, ?_⟩
  · simp [hk, unitVector]
  · intro t ht
    obtain ⟨hl, hu⟩ := mem_Icc.mp ht
    cases t with
    | zero => omega
    | succ t => exact hm t hu

theorem concentrated (v : Fin n → ℂ) (hn : ∑ i, Complex.normSq (v i) = 1)
    (h₀ : 1 ≤ Complex.normSq (v 0)) :
    ‖v 0‖ = 1 ∧ ∀ j : Fin n, j ≠ 0 → v j = 0 := by
  have he := add_sum_erase univ (fun i => Complex.normSq (v i)) (mem_univ 0)
  have hpos : 0 ≤ ∑ i ∈ univ.erase (0:Fin n), Complex.normSq (v i) :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [hn] at he
  constructor
  · have ho : Complex.normSq (v 0) = 1 := by linarith
    rw [Complex.normSq_eq_norm_sq] at ho
    nlinarith [norm_nonneg (v 0)]
  · intro j hj
    have hh := single_le_sum (f := fun i => Complex.normSq (v i))
      (fun _ _ => Complex.normSq_nonneg _) (mem_erase.mpr ⟨hj, mem_univ j⟩)
    exact Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg (v j)])

theorem flat (v : Fin n → ℂ) (hn : ∑ i, Complex.normSq (v i) = 1)
    (h₀ : 1 ≤ Complex.normSq (v 0)) (z : ℂ) : ‖tiPolyEval v z‖ = 1 := by
  obtain ⟨hv, hh⟩ := concentrated v hn h₀
  rw [tiPolyEval, sum_eq_single (0:Fin n)]
  · simpa using hv
  · intro j _ hj
    rw [hh j hj, zero_mul]
  · simp

end Qatlib.Papers.OrderedInsert99.MainResults.Momentum
