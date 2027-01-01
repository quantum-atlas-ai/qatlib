/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapFilter
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact tied minima and the terminal energy displacement
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


variable {w : ℕ}

/-- Relative squared distance of a weight from the all-ones layer. -/
def deviation (n w : ℕ) := (1-(w:ℝ)/n)^2

/-- The relative squared deviation is between zero and one. -/
theorem deviation_range (hn : 0 < n) (hw : w ≤ n) :
    deviation n w ∈ Icc (0:ℝ) 1 := by
  have hl : 0 ≤ (w:ℝ)/n := by positivity
  have hu : (w:ℝ)/n ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hw)
  exact ⟨sq_nonneg _,(pow_le_pow_left₀ (sub_nonneg.mpr hu) (sub_le_self _ hl) 2).trans_eq
    (one_pow _)⟩

/-- Exact factorization in the terminal well. The factor n−w−1
makes the two final weight layers degenerate. -/
theorem terminal_factor (n w : ℕ) :
    cost13 3 n w - cost13 3 n n =
      ((n:ℝ)-w)*(n-w-1:ℝ)*(7*w-n+2:ℝ)/6 := by
  unfold cost13
  push_cast
  ring

/-- In the right well the two tied layers are exactly the minimizing
weights, independently of the parity of n. -/
theorem right_minima (hn : 10000 ≤ n) (hw : w ≤ n) (hc : cut n < w) :
    cost13 3 n n ≤ cost13 3 n w ∧
    (cost13 3 n w = cost13 3 n n ↔ w=n ∨ w=n-1) := by
  have hb : (3:ℝ)*n ≤ 7*w := by
    unfold cut at hc
    exact_mod_cast (show 3*n ≤ 7*w by omega)
  have hs : 0 < 7*(w:ℝ)-n+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  by_cases h : w=n ∨ w=n-1
  · have he : cost13 3 n w = cost13 3 n n := by
      rcases h with h|h
      · rw [h]
      · rw [h,(right_trial (by omega : 1 ≤ n)).2.1]
    exact ⟨he.ge,iff_of_true he h⟩
  have ht : (w:ℝ)+2 ≤ n := by exact_mod_cast (show w+2 ≤ n by omega)
  have he : cost13 3 n n < cost13 3 n w := by
    rw [← sub_pos,terminal_factor]
    have h₀ : 0 < (n:ℝ)-w := by linarith
    have h₁ : 0 < (n:ℝ)-w-1 := by linarith
    positivity
  exact ⟨he.le,iff_of_false he.ne' h⟩

/-- Away from density one the right endpoint energies grow at least
quadratically in the relative displacement, up to an explicit order
n squared correction. -/
theorem right_cost (hn : 10000 ≤ n) (hw : w ≤ n) (hc : cut n < w) :
    (n:ℝ)^3*(1/6+deviation n w/3)-(n:ℝ)^2 ≤ cost13 3 n w+penalty n w := by
  have hp : 0 < n := by omega
  have hb : (3:ℝ)*n ≤ 7*w := by
    unfold cut at hc
    exact_mod_cast (show 3*n ≤ 7*w by omega)
  have hx : 2*(n:ℝ) ≤ 7*w-n+2 := by linarith
  have h₀ : 0 ≤ ((n:ℝ)-w)*(n-w-1:ℝ) := by
    rcases hw.eq_or_lt with h|h
    · rw [h,sub_self,zero_mul]
    have h₁ : (w:ℝ)+1 ≤ n := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)
  have hd : (n:ℝ)^3*deviation n w = n*((n:ℝ)-w)^2 := by
    unfold deviation
    field_simp
  have ht := (right_trial hp).1
  unfold pairs at ht
  linarith only [terminal_factor n w,ht,hd,mul_le_mul_of_nonneg_left hx h₀,
    sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) n,(penalty_bounds n w).1,
    show 0 ≤ (n:ℝ)*w by positivity]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
