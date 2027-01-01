/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.Experiment

@[expose] public section

/-!
# A two-sided checker and its coherent majority

The checker may use arbitrary internal states. For the promise on
page 4 of [HoyerMoscaDeWolf2003], we take 12d+1 fresh copies to
achieve error at most 2⁻ᵈ on every address.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {X I W Y Z : Type} [Fintype W] [DecidableEq W] {V : Verifier X I W}

/-- Number of independent checker outputs used at precision d. -/
def samples (d : ℕ) : ℕ := 2 * (6 * d) + 1

/-- Tolerance corresponding to d bits of confidence. -/
def tolerance (d : ℕ) : ℝ := (1 / 2 : ℝ) ^ d

/-- The probability tolerance is between zero and one, even for d = 0. -/
theorem tolerance_bounds (d : ℕ) : 0 ≤ tolerance d ∧ tolerance d ≤ 1 :=
  ⟨by unfold tolerance; positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

namespace Verifier

variable (V : Verifier X I W)

/-- The full state produced by one checker execution at the chosen address. -/
def column (x : X) (i : I) : QState W := fun w => V.gate x i w V.blank

/-- The input promise on each checker, including both false positives and false negatives. -/
def Reliable (x : X) (f : I → Bool) : Prop :=
  ∀ i, mass (V.column x i) (fun w => decide (V.answer w ≠ f i)) ≤ 1 / 10

/-- The single checker is normalized at every address. -/
theorem column_norm (x : X) (i : I) : Normalized (V.column x i) :=
  column_normalized (V.unitary x i) _

/-- Probability of a positive output from a single check. -/
def yes (x : X) (i : I) := mass (V.column x i) V.answer

/-- The complete majority-test record on fresh blank inputs. -/
def record (x : X) (i : I) (d : ℕ) : QState (Fin (samples d) → W) :=
  fun y => ∏ j, V.column x i (y j)

/-- The tensor-product checker actually prepares the majority record. -/
theorem record_eq (x : X) (i : I) (d : ℕ) (y : Fin (samples d) → W) :
    parallelCheck (samples d) (V.gate x i) y (fun _ => V.blank) = V.record x i d y := rfl

/-- The fresh joint record is normalized. -/
theorem record_norm (x : X) (i : I) (d : ℕ) : Normalized (V.record x i d) :=
  column_normalized (parallel_check_unitary _ _ (V.unitary x i)) (fun _ => V.blank)

/-- Probability of a positive majority among the fresh checker runs. -/
def accept (x : X) (i : I) (d : ℕ) : ℝ :=
  mass (V.record x i d) (majority V.answer)

variable {V} {x : X} {f : I → Bool}

/-- A marked address gives a positive flag with probability at least 9/10. -/
theorem Reliable.true_yes (h : V.Reliable x f) {i : I} (hi : f i = true) :
    9 / 10 ≤ V.yes x i := by
  have hh := h i
  have he : (fun w => decide (V.answer w ≠ f i)) = fun w => !(V.answer w) := by
    funext w
    rw [hi]
    cases V.answer w <;> rfl
  rw [he, mass_not (V.column_norm x i)] at hh
  unfold yes
  linarith

/-- An unmarked address gives a positive flag with probability at most 1/10. -/
theorem Reliable.false_yes (h : V.Reliable x f) {i : I} (hi : f i = false) :
    V.yes x i ≤ 1 / 10 := by
  have hh := h i
  have he : (fun w => decide (V.answer w ≠ f i)) = V.answer := by
    funext w
    rw [hi]
    cases V.answer w <;> rfl
  rwa [he] at hh

/-- For any desired precision the majority read from the fresh joint state
has error at most 2⁻ᵈ, on either value of the underlying bit. -/
theorem Reliable.majority_error (h : V.Reliable x f) (i : I) (d : ℕ) :
    mass (V.record x i d) (fun y => decide (majority V.answer y ≠ f i)) ≤ tolerance d := by
  let v : EuclideanSpace ℂ W := WithLp.toLp 2 (V.column x i)
  have hn : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    exact V.column_norm x i
  have he : ∑ w, (if V.answer w ≠ f i then ‖v w‖ ^ 2 else 0) ≤ (1 : ℝ) / 3 := by
    simpa only [v, PiLp.toLp_apply, mass, decide_eq_true_eq] using
      (h i).trans (by norm_num : (1 : ℝ) / 10 ≤ 1 / 3)
  have hh := fresh_majority_error (6 * d) V.answer (f i) v hn he
  have hb : (2 : ℝ) / 3 * (8 / 9) ^ (6 * d) ≤ tolerance d := by
    rw [pow_mul]
    exact (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  refine le_trans (le_of_eq ?_) (hh.trans hb)
  unfold mass
  refine Finset.sum_congr rfl fun y _ => ?_
  change (if decide (majority V.answer y ≠ f i) then ‖V.record x i d y‖ ^ 2 else 0) =
    (if majority V.answer y ≠ f i then ‖V.record x i d y‖ ^ 2 else 0)
  by_cases hy : majority V.answer y ≠ f i <;> simp [hy]

/-- A true index survives the majority filter up to the chosen tolerance. -/
theorem Reliable.accept_true (h : V.Reliable x f) {i : I} (hi : f i = true) (d : ℕ) :
    1 - tolerance d ≤ V.accept x i d := by
  have hh := h.majority_error i d
  have he : (fun y : Fin (samples d) → W => decide (majority V.answer y ≠ f i)) =
      fun y => !(majority V.answer y) := by
    funext y
    rw [hi]
    cases majority V.answer y <;> rfl
  rw [he, mass_not (V.record_norm x i d)] at hh
  unfold accept
  linarith

/-- An unmarked index survives the majority filter with probability at most 2⁻ᵈ. -/
theorem Reliable.accept_false (h : V.Reliable x f) {i : I} (hi : f i = false) (d : ℕ) :
    V.accept x i d ≤ tolerance d := by
  have hh := h.majority_error i d
  have he : (fun y : Fin (samples d) → W => decide (majority V.answer y ≠ f i)) =
      majority V.answer := by
    funext y
    rw [hi]
    cases majority V.answer y <;> rfl
  rwa [he] at hh

end Verifier

end Qatlib.Papers.BndErrSearch03.MainResults.Search
