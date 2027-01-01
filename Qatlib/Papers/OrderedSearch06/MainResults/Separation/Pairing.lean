/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Testing
public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Alternation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Cancellation of symmetric and skew coefficients in the dual test
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation


open Qatlib.Papers.OrderedSearch06.SdpForm
open Finset

variable {n k j : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℂ}

/-- Part of the three-stage evaluation left over after removing the fixed bias. -/
def remainder (A : ℕ → Matrix (Fin n) (Fin n) ℂ) (a b c : ℕ → ℝ) (j : ℕ) : ℝ :=
  2 * coeff (A 1) j * a j + 2 * coeff (A 2) j * b j +
    2 * coeff (A 3) j * c j - slope n j * a j

/-- Pair the two displacements of each nonconstant frequency.
Only the symmetric part of the first two measures and the skew part of
the last two measures can affect the result. -/
theorem pair [NeZero n] (h : SolvesPaperSDP n k A) (hk : k = 3 ∨ k = 4)
    (a b c : ℕ → ℝ) (hj : j ∈ Ico 1 n) :
    remainder A a b c j + remainder A a b c (n-j) =
      (coeff (A 1) j + coeff (A 1) (n-j)) * (a j + b j + (a (n-j) + b (n-j))) +
      2 * coeff (A 3) j * (b j + c j - (b (n-j) + c (n-j))) := by
  obtain ⟨hb,hm,hs⟩ := decomposition h hk hj
  obtain ⟨hb',hm',_⟩ := decomposition h hk (mirror hj)
  rw [Nat.sub_sub_self (mem_Ico.mp hj).2.le] at hb' hm'
  have he : coeff (A 3) (n-j) = -coeff (A 3) j := by linarith
  unfold remainder
  rw [← hb,← hb',hm,hm',he]
  ring

/-- The two dual moment equations are allowed a common absolute tolerance.
With three queries the second equation is redundant. -/
def Residual (n k : ℕ) (a b c : ℕ → ℝ) (e : ℝ) : Prop :=
  ∀ j ∈ Ico 1 n, |a j + b j + (a (n-j) + b (n-j))| ≤ e ∧
    (k = 3 ∨ |b j + c j - (b (n-j) + c (n-j))| ≤ e)

/-- The coefficient bound turns a dual moment tolerance into a uniform
upper bound on each reflected pair. -/
theorem pair_bound [NeZero n] (h : SolvesPaperSDP n k A) (hk : k = 3 ∨ k = 4)
    {a b c : ℕ → ℝ} {e : ℝ} (he : 0 ≤ e) (hr : Residual n k a b c e) (hj : j ∈ Ico 1 n) :
    remainder A a b c j + remainder A a b c (n-j) ≤ 4 * (n:ℝ)^2 * e := by
  obtain ⟨hu,hv⟩ := hr j hj
  have hb : |coeff (A 1) j + coeff (A 1) (n-j)| ≤ 2 * (n:ℝ)^2 := by
    refine (abs_add_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (coeff_bound h 1 (by omega) _) (coeff_bound h 1 (by omega) _)
  rw [pair h hk a b c hj,
    show 4 * (n:ℝ)^2 * e = 2 * (n:ℝ)^2 * e + 2 * (n:ℝ)^2 * e by ring]
  apply add_le_add
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hb hu (abs_nonneg _) (by positivity)
  · rcases hv with rfl | hv
    · rw [terminal h hj,mul_zero,zero_mul]
      positivity
    · refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (coeff_bound h 3 (by omega) _) (by norm_num))
        hv (abs_nonneg _) (by positivity)

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
