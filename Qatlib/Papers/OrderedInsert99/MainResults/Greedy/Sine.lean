/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Optimal
public import Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic.Expansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lower bound from the four outermost reciprocal sines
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



/-- The angle and unnormalized contribution of the jth odd mode. -/
def theta (n j : ℕ) := pi * (2*j+1:ℝ)/(2*n)

def contribution (n j : ℕ) := (Real.sin (theta n j))⁻¹

theorem odd_sum (n : ℕ) [NeZero n] :
    sinSum n = 1 / (n:ℝ) * ∑ j ∈ range n, contribution n j := by
  rw [sinSum, test_sum (NeZero.pos n) (fun j => (Real.sin (pi*j/(2*n)))⁻¹)]
  simp [contribution, theta]

theorem positive (h : j < n) : 0 < contribution n j := by
  have hn : 0 < n := by omega
  have hh : 2*(j:ℝ)+1 < 2*n := by exact_mod_cast (by omega : 2*j+1 < 2*n)
  apply inv_pos.mpr
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold theta
    positivity
  rw [theta, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left hh Real.pi_pos

theorem symmetric (h : j < n) : contribution n (n-1-j) = contribution n j := by
  have hn : 0 < n := by omega
  have he : theta n (n-1-j) = pi - theta n j := by
    rw [theta, theta, Nat.cast_sub (by omega : j ≤ n-1), Nat.cast_sub hn, Nat.cast_one]
    field_simp
    ring
  rw [contribution, contribution, he, Real.sin_pi_sub]

theorem term_lower (h : j < n) : 2*(n:ℝ) / (pi*(2*j+1)) ≤ contribution n j := by
  have hn : 0 < n := by omega
  have hv : 0 < theta n j := by unfold theta; positivity
  have hs : 0 < Real.sin (theta n j) := inv_pos.mp (positive h)
  have hw := one_div_le_one_div_of_le hs (Real.sin_le hv.le)
  rw [one_div, one_div, theta, inv_div] at hw
  exact hw

theorem four_terms (hn : 4 ≤ n) : 16 / (3*pi) ≤ sinSum n := by
  let : NeZero n := ⟨by omega⟩
  have hh : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let s : Finset ℕ := {0,1,n-1,n-1-1}
  have hs : s ⊆ range n := by
    intro i hi
    simp only [s, mem_insert, mem_singleton] at hi
    exact mem_range.mpr (by omega)
  have hp := sum_le_sum_of_subset_of_nonneg (f := contribution n) hs
    (fun _ h _ => (positive (mem_range.mp h)).le)
  unfold s at hp
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_pair (by omega),
    symmetric (show 1 < n by omega)] at hp
  have hr : contribution n (n-1) = contribution n 0 := by
    simpa using symmetric (show 0 < n by omega)
  rw [hr] at hp
  have h₀ := term_lower (show 0 < n by omega)
  have h₁ := term_lower (show 1 < n by omega)
  norm_num at h₀ h₁
  rw [odd_sum, one_div, ← div_eq_inv_mul, le_div_iff₀ hh]
  field_simp at h₀ h₁ ⊢
  linarith only [mul_le_mul_of_nonneg_left hp Real.pi_pos.le, h₀,h₁]

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
