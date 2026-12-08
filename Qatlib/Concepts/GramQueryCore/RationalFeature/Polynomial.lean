/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact rational tensor-feature identities

Squaring the inner product of two two-coordinate rational vectors agrees with
the pairing of their explicit tensor features. A signed-square target is linear
in those features and takes distinct values on the standard basis vectors.
These identities concern the explicit rational model.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Concepts.GramQueryCore.RationalFeature

/-- The rational inner-product polynomial for two two-coordinate features. -/
def ip (ai aj bi bj : ℚ) : ℚ := ai * aj + bi * bj
/-- The square of the rational feature inner-product polynomial. -/
def kern (ai aj bi bj : ℚ) : ℚ := ip ai aj bi bj * ip ai aj bi bj
/-- The four-coordinate tensor-feature inner-product polynomial. -/
def phiIP (ai aj bi bj : ℚ) : ℚ :=
  ai*ai*aj*aj + ai*bi*aj*bj + bi*ai*bj*aj + bi*bi*bj*bj

/-- The squared inner-product polynomial equals its tensor-feature expansion. -/
theorem kern_eq_phiIP (ai aj bi bj : ℚ) :
    kern ai aj bi bj = phiIP ai aj bi bj := by
  unfold kern ip phiIP
  ring

example : kern 1 0 0 1 = 0 := by unfold kern ip; norm_num
example : kern 1 (3/5) 0 (4/5) = 9/25 := by unfold kern ip; norm_num
example : kern 0 (3/5) 1 (4/5) = 16/25 := by unfold kern ip; norm_num

/-- The rational signed-square target polynomial. -/
def fval (ai bi : ℚ) : ℚ := ai * ai - bi * bi

/-- The linear functional on the explicit tensor features. -/
def vOdot (ai bi : ℚ) : ℚ :=
  1*(ai*ai) + 0*(ai*bi) + 0*(bi*ai) + (-1)*(bi*bi)

/-- The signed-square target equals the explicit feature linear functional. -/
theorem signed_square_eq_feature_pairing (ai bi : ℚ) : fval ai bi = vOdot ai bi := by
  unfold fval vOdot
  ring

example : fval 1 0 = 1 := by norm_num [fval]
example : fval 0 1 = -1 := by norm_num [fval]
example : fval (3/5) (4/5) = -7/25 := by norm_num [fval]

/-- No constant rational function realizes the signed-square target on all inputs. -/
theorem constant_map_cannot_realize :
    ¬ ∃ c : ℚ, ∀ (ai bi : ℚ), fval ai bi = c := by
  intro h
  obtain ⟨c, hc⟩ := h
  have h0 : (1:ℚ) * 1 - 0 * 0 = c := hc 1 0
  have h1 : (0:ℚ) * 0 - 1 * 1 = c := hc 0 1
  simp at h0 h1
  linarith

example : fval 1 0 ≠ fval 0 1 := by
  norm_num [fval]

end Qatlib.Concepts.GramQueryCore.RationalFeature
