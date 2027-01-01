/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Odd
public import Qatlib.Papers.OrderedInsert99.MainResults.Momentum.Equivalence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local optimality of the greedy phase and the one-query threshold
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Greedy

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)
open Momentum

variable {n k j : ℕ}



variable [NeZero n]

/-- Among all next phases after the same pre-query state, alignment maximizes
the probability at this stopping time. No multistep optimality is required. -/
theorem local_optimum (t : ℕ) (α : ℕ → Idx n → ℝ) (h : psi n α t = wave n t) :
    successProbability n (t+1) α ≤ prob n (t+1) := by
  have hn := NeZero.pos n
  have he : ∀ p, ‖psi n α (t+1) p‖ = value n (t+1) p := by
    intro p
    rw [psi, phase_norm, h, step]
  rw [prob, successProbability, successProbability, amplitude, Complex.norm_real, Real.norm_eq_abs]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine le_trans (norm_sum_le _ _) ?_
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (total_nonneg _ _)), total, mul_sum]
  apply sum_le_sum
  intro p _
  rw [norm_mul, norm_star, he, targetAmp_norm _ _ hn]
  split
  · exact le_rfl
  · rw [zero_mul, inactive _ _ (by assumption), mul_zero]

theorem single_limit (h : ExactInvariantAlgorithm n 1) : n ≤ 2 := by
  by_contra! hn
  obtain ⟨q, h₀, h₁, _, hm, _⟩ := (Momentum.program_iff n 1).mp h
  have he : Circle.matchAt 1 (q 1) (q 0) := hm 1 (by decide)
  rw [h₀, (Circle.terminal_iff _).mp h₁, Circle.match_iff] at he
  let i : Fin n := ⟨1, by omega⟩
  have hi : i.val ≠ 0 := by simp [i]
  have hw := he.2 i hi
  rw [Circle.last_mirror i hi, Circle.last, ite_eq_right hi,
    ite_eq_right (by decide : ¬ 2 ∣ 1), one_mul] at hw
  have hz : Circle.skew n i = 0 := by linarith only [hw, Circle.skew_forced i hi]
  rw [Circle.skew, ite_eq_right hi] at hz
  have ht : (2:ℝ) < n := by exact_mod_cast hn
  have hh : (0:ℝ) < n - 2*i.val := by simpa [i, sub_pos] using ht
  exact (div_pos hh (by positivity)).ne' hz

theorem four_first_time : prob 4 3 = 1 ∧ ∀ t < 3, prob 4 t < 1 := by
  have hs : prob 4 1 < 1 := lt_of_le_of_ne (unit_bound _ _) (fun h =>
    (by decide : ¬ 4 ≤ 2) (single_limit ⟨_, (fixed_iff _ _).mp h⟩))
  refine ⟨(fixed_iff _ _).mpr (four_exact _ le_rfl), fun t ht => ?_⟩
  have he : prob 4 2 < 1 := lt_of_le_of_ne (unit_bound _ _) (fun h =>
    hs.ne (even_time (by decide) h))
  exact lt_of_le_of_lt (monotone 4 (by omega)) he

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
