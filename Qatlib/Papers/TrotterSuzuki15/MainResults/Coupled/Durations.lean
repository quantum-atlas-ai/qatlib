/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Clock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The three duration identities for an exact local quadratic product
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Filter Set
open scoped Topology


/-- Signed duration of each of the two outer position shears. -/
def outer (a s : ℝ) := a*sine a s / (1 + cosine a s)

/-- Derivative of the signed outer duration on the short arc. -/
def slope (a s : ℝ) := a / (1 + cosine a s)

/-- The local factorization starts at the identity. -/
theorem outer_zero (a : ℝ) : outer a 0 = 0 := by simp [outer,(clock_zero a).2]

/-- The time derivative of each outer shear can be written without
a quotient of sine by the frequency. -/
theorem outer_derivative {a s : ℝ} (ha : a ≤ 3) (hs : |s| ≤ 1/2) :
    HasDerivAt (outer a) (slope a s) s := by
  have hc := clock_positive ha hs
  have hn : 1 + cosine a s ≠ 0 := by positivity
  obtain ⟨hv,hd⟩ := clock_derivative a s
  have h := (hv.const_mul a).div (hd.const_add 1) hn
  unfold outer slope
  convert h using 1
  field_simp
  linear_combination -a * clock_identity a s

/-- Three scalar identities suffice to make the three actual
derivative contributions sum to the exact generator. -/
theorem scalar_relations {a s : ℝ} (ha : a ≤ 3) (hs : |s| ≤ 1/2) :
    slope a s * sine a s = outer a s ∧
    2*slope a s = a + outer a s ^ 2 ∧ cosine a s = 1 - outer a s * sine a s := by
  have hc := clock_positive ha hs
  have hn : 1 + cosine a s ≠ 0 := by positivity
  unfold outer slope
  refine ⟨by ring,?_,?_⟩
  · field_simp
    linear_combination -a * clock_identity a s
  field_simp
  linear_combination clock_identity a s

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
