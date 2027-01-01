/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.CommonBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Variation of the filled and perturbed ground energies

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


/-- Difference of the two lowest energies, using the same interpolation time. -/
def offset (π : Equiv.Perm (Bits n)) (x : Bits n) (s : ℝ) :=
  bottom (filled π (band x)) s - energy (toggle x π) s

/-- At the initial time changing the potential makes no difference. -/
theorem offset_start (π : Equiv.Perm (Bits n)) (x : Bits n) : offset π x 0 = 0 := by
  have h (c u : Bits n → ℝ) : qform (field c 0) u = qform (kinetic n) u := by
    simp [affine_form]
  have e (b c : Bits n → ℝ) : bottom b 0 ≤ bottom c 0 := by
    have a := low_compare (field_hermitian b 0) (field_hermitian c 0) 0 (by simp [h])
    simpa only [zero_mul,add_zero,bottom] using a
  exact sub_eq_zero.mpr (le_antisymm (e _ _) (e _ _))

/-- At the end a potential with all entries at least one is compared to a zero. -/
theorem offset_end (π : Equiv.Perm (Bits n)) (x : Bits n) : 1 ≤ offset π x 1 := by
  have ha := filled_end π (show 1 ≤ band x from le_max_left _ _)
  have hb := trial_minimum (toggle x π) 1
  unfold offset
  linarith

/-- Two one-parameter estimates suffice, regardless of any degeneracies. -/
theorem offset_variation (hn : 0 < n) (π : Equiv.Perm (Bits n)) (x : Bits n) (s t : ℝ) :
    offset π x s - offset π x t ≤ 2*n*|s-t| := by
  have ha := (abs_le.mp (compare_low (filled_range π (band_range hn x).2) s t)).2
  have hb := (abs_le.mp (compare_low (cost_range (toggle x π)) s t)).1
  unfold offset energy
  linarith

end Crossing

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
