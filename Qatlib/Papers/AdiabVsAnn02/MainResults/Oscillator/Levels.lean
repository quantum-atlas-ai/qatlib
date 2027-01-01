/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Form
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Gap
public import Qatlib.Papers.AdiabVsAnn02.MainResults.OrderedPair
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ordered physical levels and a common two-dimensional variational convention
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}

/-- Unit coefficients for the first level (false) or the first two levels (true). -/
def Mode (q : Bool) (a b : ℝ) : Prop := a^2+b^2 = 1 ∧ (q = false → b = 0)

/-- The first basis direction works for either choice of level. -/
theorem first_mode (q : Bool) : Mode q 1 0 := ⟨by norm_num,fun _ => rfl⟩

/-- A normalized combination of two trial directions can be constrained
to a prescribed real hyperplane. -/
theorem plane (x y : ℝ) : ∃ a b, Mode true a b ∧ a*x+b*y = 0 := by
  by_cases h : x = 0
  · exact ⟨1,0,first_mode _,by simp [h]⟩
  have hp : 0 < x^2+y^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  refine ⟨y/√(x^2+y^2),-x/√(x^2+y^2),⟨?_,by simp⟩,by ring⟩
  rw [div_pow,div_pow,neg_sq,← add_div,sq_sqrt hp.le,add_comm,div_self hp.ne']

/-- A chosen unit eigenvector at the bottom of the physical spectrum. -/
def ground (n : ℕ) (s : ℝ) : Site n → ℝ :=
  Classical.choose (ground_pair (bushHLam_isHermitian n 1 s) (size n))

/-- The ordered physical energy at one of the two selected levels. -/
def eigen (q : Bool) (n : ℕ) (s : ℝ) :=
  mean (ground n s) (bushHLam n 1 s)+(if q then bushGapAt n s else 0)

/-- The ordered physical level in units of the inverse cube root. -/
def value (q : Bool) (n : ℕ) (s β : ℝ) :=
  (eigen q n s-baseline n s)/core n+β

/-- Both levels have the physical normalization, so their difference is
the true spectral gap in the same units. -/
theorem difference (n : ℕ) (s β : ℝ) :
    value true n s β-value false n s β = bushGapAt n s/core n := by
  simp only [value,eigen,ite_true,Bool.false_eq_true,ite_false]
  ring

/-- A spectral basis realizing the selected ground state and the next level. -/
theorem pair_exists (n : ℕ) (s : ℝ) :
    ∃ y : Site n → ℝ, Ground (bushHLam n 1 s) (ground n s) ∧
      (∑ i, (y i)^2) = 1 ∧ ground n s ⬝ᵥ y = 0 ∧
      bushHLam n 1 s *ᵥ ground n s = eigen false n s • ground n s ∧
      bushHLam n 1 s *ᵥ y = eigen true n s • y := by
  rw [eigen,eigen,← gap_eq]
  simp only [Bool.false_eq_true,ite_false,ite_true,add_zero]
  exact Classical.choose_spec (ground_pair (bushHLam_isHermitian n 1 s) (size n))

/-- The chosen direction minimizes the physical Rayleigh quotient. -/
theorem ground_min (n : ℕ) (s : ℝ) : Ground (bushHLam n 1 s) (ground n s) :=
  (pair_exists n s).choose_spec.1

/-- The two raw levels are ordered. -/
theorem eigen_le (n : ℕ) (s : ℝ) : eigen false n s ≤ eigen true n s := by
  simp only [eigen,Bool.false_eq_true,ite_false,ite_true,add_zero]
  exact le_add_of_nonneg_right (lowTwoGapD_nonneg _ _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
