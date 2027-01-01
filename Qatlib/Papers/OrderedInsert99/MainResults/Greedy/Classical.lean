/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Sine
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One-query comparison and the saturation of the classical benchmark
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Greedy

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset hiding pi
open scoped Matrix
open Complex (I exp)
open Momentum

variable {n k j : ℕ}



theorem one_improvement {n : ℕ} (hn : 3 ≤ n) : 2 / (n:ℝ) < prob n 1 := by
  let : NeZero n := ⟨by omega⟩
  rw [first]
  apply div_lt_div_of_pos_right _ (by positivity)
  rcases hn.eq_or_lt with rfl|hu
  · rw [Asymptotic.sine_three]
    norm_num
  have h : 3/2 < 16/(3*pi) := by
    rw [lt_div_iff₀ (by positivity : 0 < 3*pi)]
    linarith only [Real.pi_lt_d2]
  nlinarith only [h.trans_le (four_terms hu)]

/-- A decoder of one bit can produce at most two different correct outputs. -/
theorem one_decoder (ask : Fin n → Bool) (read : Bool → Fin n) :
    (univ.filter (fun i => read (ask i) = i)).card ≤ 2 := by
  have he : univ.filter (fun i => read (ask i) = i) ⊆ univ.image read := by
    intro i hi
    exact mem_image.mpr ⟨ask i, mem_univ _, (mem_filter.mp hi).2⟩
  exact (card_le_card he).trans (card_image_le.trans (by simp))

theorem beats_binary (hn : 3 ≤ n) (ask : Fin n → Bool) (read : Bool → Fin n) :
    ((univ.filter (fun i => read (ask i) = i)).card:ℝ) / n < prob n 1 :=
  lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast one_decoder ask read)
    (Nat.cast_nonneg _)) (one_improvement hn)

/-- At this entry in Table 1, six binary answers already distinguish
all 64 positions, and no success probability can be strictly larger. -/
theorem saturated : prob 64 6 ≤ (2:ℝ)^6 / 64 ∧
    ∃ f : Fin 64 → Fin 6 → Bool, Function.Injective f := by
  refine ⟨(unit_bound _ _).trans (by norm_num), ?_⟩
  have he : Fintype.card (Fin 64) = Fintype.card (Fin 6 → Bool) := by
    simp
  exact ⟨_, (Fintype.equivOfCardEq he).injective⟩

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
