/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Transition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A polynomial certificate for the reported q=3 crossing
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

/-- Rational comparison level used on both sides of the crossing. -/
def target : ℝ := 2191/2500

/-- Squared comparison with the target removes the radical in the
kinetic term. -/
def test (s u : ℝ) := (2*(1-s)+s*gSym 3 u-target)^2 - 16*(1-s)^2*(u*(1-u))

/-- The sign checks recover strict inequalities for the original
potential throughout either half of the weight interval. -/
theorem certify (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : target < 2*(1-s))
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (0 < test s u → target < V 3 s u) ∧ (test s u < 0 → V 3 s u < target) := by
  have h₀ := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
  have h₁ := mul_nonneg hs.1 (gSym_nonneg 3 (by norm_num) u hu.1 hu.2)
  have h₂ : 0 < 2*(1-s)+s*gSym 3 u-target+4*(1-s)*√(u*(1-u)) := by
    have hp := mul_nonneg (sub_nonneg.mpr hs.2) (sqrt_nonneg (u*(1-u)))
    linarith only [hp,h₁,ht]
  have he : test s u = (V 3 s u-target)*
      (2*(1-s)+s*gSym 3 u-target+4*(1-s)*√(u*(1-u))) := by
    rw [test,V,K]
    norm_num only [Nat.cast_ofNat]
    linarith only [congrArg ((1-s)^2 * ·) (sq_sqrt h₀)]
  rw [he]
  exact ⟨fun h => sub_pos.mp (pos_of_mul_pos_left h h₂.le),
    fun h => sub_neg.mp (neg_of_mul_neg_left h h₂.le)⟩

/-- Strict sign at a rational weight on the right of the center. -/
theorem right_witness : V 3 (8681/20000) (7/10) < target := by
  apply (certify (s := 8681/20000) (u := 7/10) (by constructor <;> norm_num) (by norm_num [target])
    (by constructor <;> norm_num)).2
  norm_num [test,gSym,target]

/-- Strict sign at a rational weight on the left of the center. -/
theorem left_witness : V 3 (4341/10000) (297/5000) < target := by
  apply (certify (s := 4341/10000) (u := 297/5000) (by constructor <;> norm_num) (by norm_num [target])
    (by constructor <;> norm_num)).2
  norm_num [test,gSym,target]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
