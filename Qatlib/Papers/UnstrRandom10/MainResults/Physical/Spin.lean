/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.PhysicalGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two orthogonal states of a single unpermuted spin

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


namespace ProductState

/-- The single-spin splitting on the identity path, including both endpoints. -/
def splitSize (s : ℝ) := Real.sqrt ((1-s)^2 + s^2)

/-- Squaring the splitting is exact. -/
theorem split_sq (s : ℝ) : splitSize s ^ 2 = (1-s)^2+s^2 :=
  Real.sq_sqrt (by positivity)

/-- The two levels stay separated throughout the interpolation. -/
theorem split_pos (s : ℝ) : 0 < splitSize s := by
  apply Real.sqrt_pos.2
  nlinarith [sq_nonneg (s-1/2)]

/-- Lower one-spin energy. -/
def base (s : ℝ) := (1 - splitSize s)/2

/-- Real amplitudes of the lower and upper states, indexed by the first bit. -/
def spin (s : ℝ) (b x : Bool) : ℝ :=
  if b = x then splitSize s+s else if b then -(1-s) else 1-s

/-- The common squared length of the two spin states. -/
def scale (s : ℝ) := (splitSize s+s)^2 + (1-s)^2

/-- No normalization denominator vanishes on the closed path. -/
theorem scale_pos (hs : 0 ≤ s) : 0 < scale s := by
  have := split_pos s
  unfold scale
  positivity

/-- Each column solves the one-spin eigenequation without divisions at the endpoints. -/
theorem spin_eq (s : ℝ) (b x : Bool) :
    ((1-s)/2+s*x.toNat)*spin s b x - (1-s)/2*spin s b (!x) =
      (base s+splitSize s*b.toNat)*spin s b x := by
  have e := split_sq s
  cases b <;> cases x <;> norm_num [spin,base] <;> nlinarith

/-- Summing over the two spin labels resolves a computational-basis coordinate. -/
theorem spin_columns (s : ℝ) (x y : Bool) :
    ∑ b, spin s b x*spin s b y = if x = y then scale s else 0 := by
  cases x <;> cases y <;> simp [spin,scale] <;> ring

/-- Summing over the two computational coordinates instead gives orthogonal states. -/
theorem spin_rows (s : ℝ) (x y : Bool) :
    ∑ b, spin s x b*spin s y b = if x = y then scale s else 0 := by
  cases x <;> cases y <;> simp [spin,scale] <;> ring

end ProductState

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
