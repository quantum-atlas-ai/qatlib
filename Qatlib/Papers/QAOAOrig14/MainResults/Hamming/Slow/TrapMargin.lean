/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapGround
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common forbidden band for the moving projection and the terminal window
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


/-- A common exponential decay factor, allowing an inhomogeneous
right-hand side in the forbidden-strip equation. -/
def decayRate : ℝ := 199999/200000

/-- This fixed factor gives an exponential estimate in the distance
from the edge of the strip. -/
theorem decay_bounds : 0 < decayRate ∧ decayRate < 1 := by norm_num [decayRate]

private theorem diagonal_floor (hn : 10000 ≤ n) {w : ℕ} (hw : Interior n w 0)
    (hs : s ∈ Icc (0:ℝ) 1) :
    1000000 ≤ onsite 3 n w s-s*trial 3 n := by
  have h₀ : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (10000:ℝ)^3 ≤ (n:ℝ)^3 := pow_le_pow_left₀ (by norm_num) h₀ 3
  have h₂ : (n:ℝ)^2/8 ≤ (Nat.choose (n-1) 2:ℝ) := by
    rw [Nat.cast_choose_two ℝ,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    nlinarith [sq_nonneg ((n:ℝ)-100)]
  have h₃ : 1000000 ≤ (Nat.choose (n-1) 2:ℝ)*((n:ℝ)/2) := by
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) n)]
  have h₄ : trial 3 n + 1000000 ≤ cost13 3 n w := by
    linarith only [h₁,diagonal_margin (le_refl 3) hn hw]
  unfold onsite
  linarith only [mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left h₄ hs.1]

/-- The cut is forbidden up to one full unit above the original
uniform trial, even with a residual of size one in each row. -/
theorem strip_margin (hn : 10000 ≤ n) {w : ℕ} (hw : Interior n w 0)
    (hs : s ∈ Icc (0:ℝ) 1) {e : ℝ} (he : e ≤ s*trial 3 n + 1) :
    0 < onsite 3 n w s-e ∧
      hopping n w s + hopping n (w-1) s + 1 ≤ decayRate*(onsite 3 n w s-e) := by
  have ha := diagonal_floor hn hw hs
  have hb := (row_margin (le_refl 3) hn hw hs (le_refl (s*trial 3 n))).2
  unfold rate at hb
  unfold decayRate
  constructor <;> linarith only [ha,hb,he]

/-- A fixed low-energy window suffices near the endpoint. It is
separated from the forbidden strip uniformly in the size. -/
theorem late_window (hn : 10000 ≤ n) (hs : 9/10 ≤ s) :
    (n:ℝ)^3/5 ≤ s*trial 3 n + 1 := by
  have h₀ : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have ht : (n:ℝ)^3*(1/4) ≤ trial 3 n := by
    unfold trial gSym
    push_cast
    have hh : 99/100*(n:ℝ)^2 ≤ ((n:ℝ)-1)*(n-2:ℝ) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) n),
      show 0 ≤ (n:ℝ)^3 by positivity]
  linarith only [ht,mul_le_mul_of_nonneg_right hs
    (show 0 ≤ trial 3 n from le_trans (by positivity) ht),
    show 0 ≤ (n:ℝ)^3 by positivity]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
