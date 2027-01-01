/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Spread.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniformly many assignments beat the mean by half a standard deviation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Spread

variable {n : ℕ}
open scoped BigOperators
open Readout Physical GridBound

variable {D m k : ℕ} {A : E3Instance n}

/-- Test the positive parity tail. -/
def tail (m : ℕ) (s : ℝ) : ℝ := if Real.sqrt m / 2 ≤ s then 1 else 0

private theorem pointwise (m : ℕ) (s : ℝ) :
    (m:ℝ) * s^2 ≤ (m:ℝ)^2 / 4 + (1/2048) * s^4 +
      (512 * (m:ℝ)^2) * (tail m s + tail m (-s)) := by
  have h₁ : (m:ℝ) * s^2 ≤ (1/2048) * s^4 + 512 * (m:ℝ)^2 := by
    nlinarith only [sq_nonneg (s^2 - 1024 * (m:ℝ))]
  have h₂ := sq_nonneg (m:ℝ)
  unfold tail
  split_ifs with h h' h'
  · linarith only [h₁,h₂]
  · linarith only [h₁,h₂]
  · linarith only [h₁,h₂]
  · have he : s^2 ≤ (m:ℝ)/4 := by
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m),
        mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr (le_of_not_ge h'))]
    nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) m),sq_nonneg (s^2)]

/-- The uniform measure of the positive tail is bounded below independently
of signs, dimension and occurrence counts. -/
theorem many (hm : 0 < A.numEquations) :
    (1:ℝ)/4096 ≤ 𝔼 x, tail A.numEquations (score A x) := by
  let e : Equiv.Perm (Basis n) := ⟨flip Finset.univ,flip Finset.univ,
    flip_flip Finset.univ,flip_flip Finset.univ⟩
  have he : (𝔼 x, tail A.numEquations (-score A x)) =
      𝔼 x, tail A.numEquations (score A x) :=
    Fintype.expect_equiv e _ _ fun x => by simp [e,negate]
  have hi := Finset.expect_le_expect (s := Finset.univ)
    (fun x _ => pointwise A.numEquations (score A x))
  rw [← Finset.mul_expect,second,Finset.expect_add_distrib,Finset.expect_add_distrib,
    Fintype.expect_const,← Finset.mul_expect,← Finset.mul_expect,
    Finset.expect_add_distrib,he] at hi
  apply le_of_mul_le_mul_left _ (show 0 < (A.numEquations:ℝ)^2 by positivity)
  linarith only [hi,fourth A,sq_nonneg (A.numEquations:ℝ)]

end Qatlib.Papers.QAOABddOcc14.MainResults.Spread
