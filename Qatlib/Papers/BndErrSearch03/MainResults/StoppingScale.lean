/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.Growth
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Locating the useful round without giving the count to the circuit

The schedule of [HoyerMoscaDeWolf2003, p. 7] is indexed by the
number of amplification steps. For a singleton we run the initial
query even though the logarithm vanishes. Only the proof uses t.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Finset

variable {X I W : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {V : Verifier X I W} {x : X} {f : I → Bool}

/-- The last improvement count in the complete search, depending only on n. -/
def lastRound (n : ℕ) : ℕ := Nat.clog 9 n - 1

/-- One successful round, for use in the analysis with a positive solution count. -/
def target (n t : ℕ) : ℕ := Nat.log 9 (n / t) - 1

/-- The full search includes the analytical target for every count. -/
theorem target_le_last (n t : ℕ) : target n t ≤ lastRound n :=
  Nat.sub_le_sub_right ((Nat.log_mono_right (Nat.div_le_self n t)).trans
    (Nat.log_le_clog 9 n)) _

private theorem scale_sqrt {m : ℕ} {z : ℝ} (h : (9 : ℝ) ^ m ≤ z) :
    (3 : ℝ) ^ m ≤ Real.sqrt z := by
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num
  exact h

/-- Exponential work at the last scheduled round is at most the square
root of the number of indices, including the singleton case. -/
theorem last_sqrt {n : ℕ} (hn : 0 < n) :
    (3 : ℝ) ^ lastRound n ≤ Real.sqrt n := by
  apply scale_sqrt
  by_cases h : 1 < n
  · have hp : 9 ^ lastRound n ≤ n := (Nat.pow_pred_clog_lt_self (by decide : 1 < 9) h).le
    exact_mod_cast hp
  have he : n = 1 := by omega
  simp [he, lastRound]

/-- Work at the target round is bounded by the square root of n/t,
without rounding the final real ratio. -/
theorem target_sqrt {n t : ℕ} (ht : 0 < t) (hn : t ≤ n) :
    (3 : ℝ) ^ target n t ≤ Real.sqrt ((n : ℝ) / t) := by
  apply scale_sqrt
  rw [le_div_iff₀ (by positivity : 0 < (t : ℝ))]
  have hd := (Nat.div_pos hn ht).ne'
  have hp : 9 ^ target n t ≤ n / t := Nat.pow_le_of_le_log hd (Nat.sub_le _ _)
  exact_mod_cast (Nat.le_div_iff_mul_le ht).mp hp

/-- The choice of target obeys the two weight inequalities. When the
marked fraction is large, no improvement is required. -/
theorem target_bounds {n t : ℕ} (ht : 0 < t) (hn : t ≤ n) :
    1 / 81 ≤ 9 ^ target n t * ((t : ℝ) / n) ∧
    (target n t = 0 ∨ 9 ^ target n t * ((t : ℝ) / n) ≤ 1 / 9) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le ht hn
  have hd : Nat.log 9 (n/t) < target n t + 2 := by unfold target; omega
  have ha := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_pow_of_log_lt (by decide : 1 < 9) hd)
  have har : (n : ℝ) < 9 ^ (target n t + 2) * t := by exact_mod_cast ha
  rw [pow_add] at har
  rw [← mul_div_assoc, le_div_iff₀ hn', div_le_iff₀ hn']
  refine ⟨by linarith, ?_⟩
  by_cases hz : target n t = 0
  · exact Or.inl hz
  have hs : target n t + 1 ≤ Nat.log 9 (n/t) := by unfold target at *; omega
  have hp := Nat.pow_le_of_le_log (Nat.div_pos hn ht).ne' hs
  have hpr : (9 : ℝ) ^ (target n t + 1) * t ≤ n := by
    exact_mod_cast (Nat.le_div_iff_mul_le ht).mp hp
  rw [pow_succ] at hpr
  exact Or.inr (by linarith)

/-- With at least one marked index, the unverified index measurement
succeeds with constant probability at a round in the schedule. -/
theorem target_success (h : V.Reliable x f) (i₀ : I) (ht : 0 < count f) :
    1 / 160 ≤ (round V i₀ (target (Fintype.card I) (count f))).prob x
      (fun z => f z.1) := by
  have hs := target_bounds ht (count_le f)
  exact (marked_at_scale h i₀ hs.1 hs.2).trans ((round V i₀ _).flagged_le x f)

end Qatlib.Papers.BndErrSearch03.MainResults.Search
