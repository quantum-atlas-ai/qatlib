/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Moments.Condition
public import Qatlib.Papers.QAOABddOcc14.MainResults.Moments.Cube
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

@[expose] public section

/-!
# The quadratic moment estimate with the 1+9D scale of (32)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Moments

open scoped BigOperators

open Incidence Readout

variable {n l D : ℕ} {T : Finset (Triple n)} {p q : Triple n} {A : E3Instance n}

/-- The scale obtained by keeping the constant term separate. -/
def radius (D : ℕ) : ℝ := Real.sqrt (1+9*(D:ℝ))

/-- The scale is positive even if the marked triple is isolated. -/
theorem radius_pos (D : ℕ) : 0 < radius D := by unfold radius; positivity

/-- At positive even order the hypercontractive weight is at least one. -/
theorem weight_one (hl : 0 < l) : 1 ≤ weight l := by
  unfold weight
  exact_mod_cast (show 1 ≤ 2*l-1 by omega)

/-- The weighted budget is exactly one for the center plus three
squares of the weight for each of at most 3D surviving neighbours. -/
theorem exact_energy (hp : p ∈ presentTriples A) (l : ℕ) (c : Basis n) :
    energy l (group (presentTriples A) p) (outside p) (coefficient A p c) (multiplicity p) =
      1 + ((near (presentTriples A) p).card:ℝ) * (3 * weight l ^ 2) := by
  let T := presentTriples A
  have h (q : Triple n) (hq : q ∈ near T p) :
      (multiplicity p q : ℝ) * coefficient A p c q ^ 2 * weight l ^ (outside p q).card =
      3 * weight l ^ 2 := by
    have hn : q ≠ p := fun e => self_notMem T p (e ▸ hq)
    rw [coefficient_sq ((mem_near T p q).mp hq).1, outside_card hq]
    simp [multiplicity,hn]
  rw [energy,group,Finset.sum_insert (self_notMem _ _),Finset.sum_congr rfl h,
    Finset.sum_const,nsmul_eq_mul,coefficient_sq hp]
  simp [multiplicity,outside,T]

/-- Even moments at the scale of (32) with no condition on the signs or
the amount of sharing among exterior variables. -/
theorem even_bound (hp : p ∈ presentTriples A) (hb : A.BoundedOccurrence D)
    (hl : 0 < l) :
    (𝔼 x : Basis n, changeAt A p x ^ (2*l)) ≤ (weight l * radius D)^(2*l) := by
  rw [← average_fill p]
  refine Finset.expect_le Finset.univ_nonempty fun c _ => ?_
  simp_rw [quadratic hp]
  refine (even_moment _ _ _ _ hl (outside_capped _ _)).trans ?_
  rw [pow_mul (weight l * radius D)]
  apply pow_le_pow_left₀ (energy_nonneg _ _ _ _)
  rw [exact_energy hp,mul_pow,radius,Real.sq_sqrt (by positivity)]
  have hs := near_card ((bounded_iff A D).mpr hb) hp
  have hf : ((near (presentTriples A) p).card:ℝ) ≤ 3 * D := by exact_mod_cast hs
  have h₁ := weight_one hl
  nlinarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg (weight l)),
    one_le_pow₀ h₁ (n := 2)]

end Qatlib.Papers.QAOABddOcc14.MainResults.Moments
