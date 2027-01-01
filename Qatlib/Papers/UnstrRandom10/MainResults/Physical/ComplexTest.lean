/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.ComplexLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real entries and the variational principle on the complex space

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {V : Type} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℝ}
variable {x y u v z : V → ℝ} {E F G a b c d t s : ℝ}


variable {K : Matrix V V ℂ}

/-- The author's off-diagonal condition includes reality of each entry. -/
def Signed (K : Matrix V V ℂ) :=
  ∀ i j, i ≠ j → (K i j).im = 0 ∧ (K i j).re ≤ 0

omit [Fintype V] [DecidableEq V] in
/-- Hermiticity enforces the missing reality condition on the diagonal. -/
theorem recover (h : K.IsHermitian) (hs : Signed K) : liftReal (reMatrix K) = K := by
  ext i j
  change ((K i j).re:ℂ) = K i j
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im]
  by_cases hi : i = j
  · subst i
    have he := congrArg Complex.im ((Matrix.IsHermitian.ext_iff.mp h) j j)
    simp at he
    linarith
  exact (hs i j hi).1.symm

omit [Fintype V] [DecidableEq V] in
/-- A real symmetric representative for the physical matrix. -/
theorem representation (h : K.IsHermitian) (hs : Signed K) :
    (reMatrix K).IsHermitian := by
  have he := isStoquastic_reMatrix h (fun i j hij => (hs i j hij).2)
  exact Matrix.IsHermitian.ext fun i j => by simpa using he.1 i j

/-- The real representative preserves the actual least level. -/
theorem least_real [Nonempty V] (h : K.IsHermitian) (hs : Signed K) :
    IsLowestEigenvalue (reMatrix K) (complexLow h) := by
  have hr := representation h hs
  have ha : complexLow h = low hr := by
    have he := lift_low hr
    have hh := recover h hs
    generalize hw : reMatrix K = C at hr he hh ⊢
    subst K
    exact he
  rw [ha]
  exact low_is_lowest hr

omit [DecidableEq V] in
/-- At a real input the complete output coordinates are real, including
the imaginary-part statement needed for a row quotient. -/
theorem real_action (h : K.IsHermitian) (hs : Signed K) (u : V → ℝ) (i : V) :
    (K *ᵥ (fun j => (u j:ℂ))) i = (((reMatrix K *ᵥ u) i:ℝ):ℂ) := by
  conv_lhs => rw [← recover h hs]
  simp [liftReal,Matrix.mulVec_apply_eq_sum]

omit [DecidableEq V] in
/-- The actual complex row quotient coincides with its ordered real value. -/
theorem row_real (h : K.IsHermitian) (hs : Signed K) (u : V → ℝ) (i : V) :
    (K *ᵥ (fun j => (u j:ℂ))) i / (u i:ℂ) =
    (((reMatrix K *ᵥ u) i / u i:ℝ):ℂ) := by
  rw [real_action h hs,Complex.ofReal_div]

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
