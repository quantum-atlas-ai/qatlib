/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Parameters
public import Qatlib.Papers.OrderedInsert99.MainResults.Certificate.FiftyTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The pair of cosine constraints on the closed half circle
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Circle

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ}



theorem even_eval (v : Fin n → ℝ) (θ : ℝ) :
    (laurentEval v (point (-θ))).re = (laurentEval v (point θ)).re := by
  rw [real_sum, real_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val = 0
  · simp [hi, weight]
  · simp only [weight_point hi, mul_neg, Real.cos_neg]

theorem half_circle (v : Fin n → ℝ) :
    Positive v ↔ ∀ θ ∈ Set.Icc 0 pi, 0 ≤ (laurentEval v (point θ)).re := by
  refine ⟨fun h θ _ => h _ (point_norm θ), fun h z hz => ?_⟩
  have ht := h |z.arg| ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩
  rcases le_total 0 z.arg with h'|h'
  · rwa [abs_of_nonneg h', point_arg hz] at ht
  · rwa [abs_of_nonpos h', even_eval, point_arg hz] at ht

/-- The free cosine polynomial A₁ in the three-query problem. -/
def free (n : ℕ) (a : Fin (n/2) → ℝ) (θ : ℝ) : ℝ :=
  ∑ i : Fin n, if hi : i.val = 0 then 0 else a (slot i hi) * Real.cos (i.val*θ)

variable [NeZero n]

theorem eval_free (a : Fin (n/2) → ℝ) (θ : ℝ) :
    (laurentEval (vector (n := n) a) (point θ)).re = 1 + free n a θ := by
  rw [real_sum, free]
  have h : (1:ℝ) = ∑ i : Fin n, if i = 0 then (1:ℝ) else 0 := by simp
  rw [h, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val = 0
  · have he : i = 0 := Fin.ext hi
    simp [he, vector_zero, weight]
  · have he : i ≠ 0 := fun h => hi (by rw [h]; rfl)
    simp only [vector, dite_eq_right hi, ite_eq_right he, weight_point hi, zero_add]
    ring

/-- The pair of inequalities in (4.42), at every real angle in the
source interval. -/
def feasible (n : ℕ) (a : Fin (n/2) → ℝ) : Prop :=
  ∀ θ ∈ Set.Icc 0 pi,
    0 ≤ 1 + free n a θ + B0fun n θ ∧ 0 ≤ 1 + free n a θ

theorem feasible_iff (a : Fin (n/2) → ℝ) :
    feasible n a ↔ Positive (vector (n := n) a) ∧ Positive (joined (vector (n := n) a)) := by
  simp only [feasible, half_circle, eval_joined, eval_free]
  exact ⟨fun h => ⟨fun t ht => (h t ht).2, fun t ht => (h t ht).1⟩,
    fun h t ht => ⟨h.2 t ht, h.1 t ht⟩⟩

theorem pair_iff (n : ℕ) [NeZero n] : exactTIProgram n 3 ↔ ∃ a, feasible n a := by
  rw [three_iff]
  constructor
  · rintro ⟨v, h₀, hs, hp, hq⟩
    obtain ⟨a, rfl⟩ := all_vectors v h₀ hs
    exact ⟨a, (feasible_iff a).mpr ⟨hp, hq⟩⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, vector_zero a, vector_symm a, (feasible_iff a).mp ha⟩

theorem fifty_two : ∃ a : Fin 26 → ℝ, feasible 52 a :=
  (pair_iff 52).mp Certificate.three_queries

end Qatlib.Papers.OrderedInsert99.MainResults.Circle
