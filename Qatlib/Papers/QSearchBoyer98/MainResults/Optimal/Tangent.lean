/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.RestartExample
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# The supporting tangent at the sparse restart optimum
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Optimal

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SearchStopping.RestartLaw


/-- Stationary root interval already certified in the numeric analysis. -/
def Root (z : ℝ) :=
  Real.tan (z/2) = z ∧ 233112/100000 < z ∧ z < 233113/100000

/-- Leading iteration coefficient at this root. -/
def coefficient (z : ℝ) := z/(4 * Real.sin (z/2)^2)

/-- The supporting line passes through zero. -/
def gap (z x : ℝ) := x - 2 * coefficient z * Real.sin x ^ 2

variable {x y z : ℝ}

/-- The contact lies inside the concave half of the first lobe. -/
theorem location (hz : Root z) :
    pi/4 < z/2 ∧ z/2 < pi/2 ∧ 0 < z ∧ 0 < Real.sin (z/2) ∧
      0 < Real.cos (z/2) := by
  have hl := hz.2.1
  have hu := hz.2.2
  have hp : 0 < z := by linarith
  have hb : z/2 < pi/2 := by linarith [Real.pi_gt_three]
  exact ⟨by linarith [Real.pi_lt_four],hb,hp,
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hb⟩⟩

/-- Coarse bounds suffice for excluding the early and later lobes. -/
theorem coarse (hz : Root z) : 0 < coefficient z ∧ coefficient z < 7/10 := by
  have he := section3OptimalConstantsSubgoal z hz.1 hz.2.1 hz.2.2
  unfold coefficient
  obtain ⟨_,_,_,_,hl,hu,_⟩ := he
  constructor <;> linarith

/-- Tangency at half the positive root of tan(z/2)=z. -/
theorem tangent (hz : Root z) :
    gap z (z/2) = 0 ∧ 2*coefficient z*Real.sin (2*(z/2)) = 1 := by
  obtain ⟨_,_,_,hs,hc⟩ := location hz
  have he := hz.1
  rw [Real.tan_eq_sin_div_cos,div_eq_iff hc.ne'] at he
  rw [gap,coefficient,Real.sin_two_mul]
  constructor
  · field_simp
    ring
  · field_simp
    linarith only [he]

/-- The derivative expressed in the double angle. -/
theorem derivative (z x : ℝ) :
    HasDerivAt (gap z) (1 - 2*coefficient z*Real.sin (2*x)) x := by
  have h := (hasDerivAt_id' x).sub (((Real.hasDerivAt_sin x).pow 2).const_mul
    (2*coefficient z))
  convert h using 1
  · rfl
  · rw [Real.sin_two_mul]
    norm_num

/-- Sine decreases after its first maximum. -/
theorem decreases (hx : pi/2 ≤ x) (hy : y ≤ pi) (h : x ≤ y) :
    Real.sin y ≤ Real.sin x := by
  rw [← Real.sin_pi_sub y,← Real.sin_pi_sub x]
  apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith [Real.pi_pos]

end Qatlib.Papers.QSearchBoyer98.MainResults.Optimal
