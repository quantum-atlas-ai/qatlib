/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Budget
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.TerminalGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The explicit tolerance statement following equation (11)

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}
namespace Crossing

variable {x y z : Bits n} {g d r : ℝ}


/-- Crude volume bound valid even at the three smallest positive sizes. -/
theorem volume (n : ℕ) : (n:ℝ) ≤ 2 * Real.sqrt ((2:ℝ)^n) := by
  have h : (n:ℝ)^2 ≤ 4*(2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      by_cases hn : n < 3
      · interval_cases n <;> norm_num
      have hl : (3:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_not_gt hn)
      rw [Nat.cast_succ,pow_succ (2:ℝ) n]
      nlinarith
  have he := Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)^n)
  nlinarith [Real.sqrt_nonneg ((2:ℝ)^n)]

/-- The threshold of (10), with N=2^n. -/
def threshold (n : ℕ) (ε : ℝ) :=
  (4096*(n:ℝ)^3 / (ε^2 * Real.sqrt ((2:ℝ)^n))) ^ (1/3:ℝ)

/-- The exact cube at a positive tolerance. -/
theorem cube (n : ℕ) (ε : ℝ) :
    threshold n ε ^ 3 = 4096*(n:ℝ)^3 / (ε^2 * Real.sqrt ((2:ℝ)^n)) := by
  unfold threshold
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- The finite spectral budget suffices for the probability bound of (10). -/
theorem cap (n : ℕ) {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) :
    144*(n:ℝ)^4 ≤ (2^n*threshold n ε^3)*ε := by
  let N := (2:ℝ)^n
  have hp : 0 < N := by unfold N; positivity
  have h := Real.sq_sqrt hp.le
  apply le_of_mul_le_mul_right _ (mul_pos he (Real.sqrt_pos_of_pos hp))
  calc
    _ ≤ 144*(n:ℝ)^4*(1*Real.sqrt N) := by gcongr
    _ = 144*(n:ℝ)^3*(n*Real.sqrt N) := by ring
    _ ≤ 144*(n:ℝ)^3*((2*Real.sqrt N)*Real.sqrt N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (volume n) (Real.sqrt_nonneg N))
        (by positivity)
    _ = 288*(n:ℝ)^3*N := by linear_combination 288*(n:ℝ)^3 * h
    _ ≤ 4096*(n:ℝ)^3*N := by gcongr; norm_num
    _ = _ := by
      rw [cube]
      change _ = N*(4096*(n:ℝ)^3/(ε^2*Real.sqrt N))*ε*(ε*Real.sqrt N)
      field_simp

/-- Uniform confidence bound of page 14. The spectral argument works
without any additional lower threshold on the sample space size. -/
theorem page_fourteen [NeZero n] {ε : ℝ} (he : 0 < ε) (h1 : ε < 1) :
    1-ε ≤ chance (fun π : Equiv.Perm (Bits n) => minGap π ≤ threshold n ε) := by
  have hn : 0 < n := NeZero.pos n
  let P := fun π : Equiv.Perm (Bits n) => threshold n ε < minGap π
  have h : chance P ≤ ε := by
    by_cases ht : threshold n ε ≤ 1
    · have hg : 0 < threshold n ε := by unfold threshold; positivity
      exact le_of_mul_le_mul_left ((budget hn hg ht).trans (cap n he h1.le))
        (by positivity : 0 < (2:ℝ)^n*threshold n ε^3)
    have hp : tally P = 0 := Finset.sum_eq_zero fun π _ =>
      no (not_lt_of_ge ((min_le_one π).trans (le_of_not_ge ht)))
    rw [chance,hp,zero_div]
    exact he.le
  have h' := chance_not P
  unfold P at h'
  simp only [not_lt] at h'
  rw [h']
  unfold P at h
  linarith

end Crossing

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
