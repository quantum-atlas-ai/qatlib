/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalization factor and the data error inside the joint complement

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
variable {I : Type} [Fintype I] {M : I → Bool} {ψ : QState I}
variable {ε r f : ℝ} {q n j : ℕ}


namespace Directed

/-- The normalizing factor N of the joint non-target in Equation (3). -/
def normalizer (ε : ℝ) := Real.sqrt (2/(1+ε))

/-- The balanced joint non-target is always populated. -/
theorem reject_pos (M : I → Bool) (h : Normalized ψ) :
    0 < mass (select M) false (joint (coin (1/2)) ψ) := by
  rw [initial_reject M h]
  have := mass_nonneg M false ψ
  positivity

/-- The inverse square root of the rejection probability is precisely N. -/
theorem normalizer_eq (M : I → Bool) (h : Normalized ψ) :
    (Real.sqrt (mass (select M) false (joint (coin (1/2)) ψ)))⁻¹ =
      normalizer (mass M false ψ) := by
  rw [initial_reject M h,← Real.sqrt_inv,inv_div,normalizer]

/-- Equation (3) in computational coordinates. All data with a zero ancilla
remain in the joint complement, even when the data are a target. -/
theorem joint_direction (M : I → Bool) (h : Normalized ψ) (a : Bool) (i : I) :
    direction (select M) false (joint (coin (1/2)) ψ) (a,i) =
      (normalizer (mass M false ψ) : ℂ) * coin (1/2) a *
        (if a then keep M false ψ i else ψ i) := by
  rw [direction,normalizer_eq M h]
  cases a <;> cases hi : M i <;> simp [keep,joint,select,hi,mul_assoc]

omit [Fintype I] in
/-- The data-failure projector is a subprojection of joint rejection. -/
theorem data_restriction (M : I → Bool) (a : QState Bool) (ψ : QState I) :
    keep (readData M) false (keep (select M) false (joint a ψ)) =
      keep (readData M) false (joint a ψ) := by
  funext x
  rcases x with ⟨b,i⟩
  cases hi : M i <;> simp [keep,readData,select,hi]

/-- Equation (4) is a conditional probability in the joint non-target direction. -/
theorem conditional_data (M : I → Bool) (h : Normalized ψ) :
    mass (readData M) false (direction (select M) false (joint (coin (1/2)) ψ)) =
      normalizer (mass M false ψ)^2 * mass M false ψ := by
  rw [direction,normalizer_eq M h,mass,keep_smul,data_restriction,scale]
  exact congrArg (normalizer (mass M false ψ)^2 * ·) (data_mass M half_coin.1 ψ false)

/-- The complement's two contributions add to unity after normalization. -/
theorem joint_target_inside (M : I → Bool) (h : Normalized ψ) :
    mass (readData M) true (direction (select M) false (joint (coin (1/2)) ψ)) =
      1 - normalizer (mass M false ψ)^2 * mass M false ψ := by
  rw [complement _ (unit_direction (reject_pos M h)),conditional_data M h]

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
