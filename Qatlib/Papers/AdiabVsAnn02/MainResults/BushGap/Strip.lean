/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Trials
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ChainGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A strip of small leaf couplings just below full Hamming weight

Choose its width after specifying a field margin. On the strip each of
the two leaf couplings has scale at most εn in units of half the
transverse interpolation factor. The terminal well itself is excluded.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

variable {m w j : ℕ} {ε : ℝ}

/-- A weight at depth j in a strip of 4m ordinary-bit layers. -/
def Strip (n m w j : ℕ) : Prop := w + j + 1 ≤ n ∧ n + j ≤ w + 4*m

/-- The sign change will be made just above this weight. -/
def divide (n m : ℕ) := n-(2*m+1)

/-- Both vertices of either cut edge lie at least m layers deep in
the strip. The cut lies in the upper half of the weight range. -/
theorem divide_inside (hm : 1 ≤ m) (hn : 8*m ≤ n) :
    n ≤ 2 * divide n m ∧ divide n m < n ∧
      Strip n m (divide n m) m ∧ Strip n m (divide n m+1) m := by
  unfold divide Strip
  omega

/-- Each root or leaf neighbor is one layer less deep at worst. -/
theorem Strip.around (h : Strip n m w (j+1)) (hn : 8*m ≤ n) :
    0 < w ∧ w < n ∧ Strip n m (w-1) j ∧ Strip n m w j ∧ Strip n m (w+1) j := by
  unfold Strip at *
  omega

/-- Either unscaled leaf edge in this window is at most εn. -/
theorem edge_small (hε : 0 ≤ ε) (h : 5*(m:ℝ) ≤ n*ε^2)
    (hw : w < n) (hc : n ≤ w + 5*m) : edge n w ≤ ε*n := by
  have hw' : (w:ℝ)+1 ≤ n := by exact_mod_cast hw
  have hc' : (n:ℝ) ≤ w+5*(m:ℝ) := by exact_mod_cast hc
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (n:ℝ)*(5*m) := mul_le_mul hw' (by linarith) (by linarith) (by positivity)
    _ ≤ n*(n*ε^2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- An integer denominator fixes a strip occupying a positive fraction
of the layers, independent of the problem size. -/
theorem strip_fraction (hε : 0 < ε) :
    ∃ b : ℕ, 8 ≤ b ∧ ∀ n : ℕ, b ≤ n →
      1 ≤ n/b ∧ 8*(n/b) ≤ n ∧ 5*((n/b:ℕ):ℝ) ≤ n*ε^2 ∧ n ≤ (2*b)*(n/b) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max (8:ℝ) (5/ε^2))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hb
  have h₃ : 8 ≤ b := by exact_mod_cast h₁.le
  have h₄ := (div_lt_iff₀ (sq_pos_of_pos hε)).mp h₂
  refine ⟨b,h₃,?_⟩
  intro n hn
  have hp : 0 < b := by omega
  have h₀ := Nat.mul_div_le n b
  have hm : 1 ≤ n/b := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hn)
  refine ⟨hm,(Nat.mul_le_mul_right _ h₃).trans h₀,?_,?_⟩
  · have ht : (b:ℝ)*((n/b:ℕ):ℝ) ≤ n := by exact_mod_cast h₀
    linarith only [mul_le_mul_of_nonneg_right h₄.le (Nat.cast_nonneg (α := ℝ) (n/b)),
      mul_le_mul_of_nonneg_right ht (sq_nonneg ε)]
  · have hq := Nat.mod_add_div n b
    have hr := Nat.mod_lt n hp
    have hh := Nat.mul_le_mul_left b hm
    rw [mul_assoc]
    omega

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
