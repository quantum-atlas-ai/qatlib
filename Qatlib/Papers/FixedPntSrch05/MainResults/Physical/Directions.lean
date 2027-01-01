/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.VerifiedAnswer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Orthogonal directions of the actually occupied plane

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

/-- Unit vector of a projected component. The zero branch is represented by zero. -/
def direction (M : I → Bool) (b : Bool) (v : QState I) :=
  (((Real.sqrt (mass M b v))⁻¹ : ℝ) : ℂ) • keep M b v

/-- Normalization is claimed only on positive-probability branches. -/
theorem unit_direction {b : Bool} (hp : 0 < mass M b ψ) :
    Normalized (direction M b ψ) := by
  change total _ = 1
  rw [direction,scale,inv_pow,Real.sq_sqrt hp.le]
  exact inv_mul_cancel₀ hp.ne'

/-- The projected directions are orthogonal with all complex phases retained. -/
theorem perpendicular (M : I → Bool) (v : QState I) :
    Qatlib.Foundations.PureStateMath.Inner (direction M true v) (direction M false v) = 0 := by
  rw [Qatlib.Foundations.PureStateMath.Inner,dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  cases hi : M i <;> simp [direction,keep,hi]

/-- A zero-mass component vanishes at every basis state. -/
theorem null_mass {b : Bool} (hz : mass M b ψ = 0) : keep M b ψ = 0 := by
  funext i
  have hi : ‖keep M b ψ i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖keep M b ψ j‖)).mp hz i
      (Finset.mem_univ i)
  simpa using hi

/-- Restore the amplitudes including the degenerate target cases. -/
theorem restore (M : I → Bool) (b : Bool) (v : QState I) :
    (Real.sqrt (mass M b v) : ℂ) • direction M b v = keep M b v := by
  rcases (mass_nonneg M b v).eq_or_lt with hz | hp
  · simp [direction,null_mass hz.symm]
  · have hn : (Real.sqrt (mass M b v) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hp).ne'
    rw [direction,smul_smul,Complex.ofReal_inv,mul_inv_cancel₀ hn,one_smul]

/-- Equations (1) and (2) on either the data space or the joint space. -/
theorem plane (M : I → Bool) (v : QState I) :
    v = (Real.sqrt (mass M true v) : ℂ) • direction M true v +
        (Real.sqrt (mass M false v) : ℂ) • direction M false v := by
  rw [restore,restore]
  funext i
  cases hi : M i <;> simp [keep,hi]

omit [Fintype I] in
/-- Restricting to an outcome commutes with rescaling a branch. -/
theorem keep_smul (M : I → Bool) (b : Bool) (z : ℂ) (v : QState I) :
    keep M b (z • v) = z • keep M b v := by
  funext i
  by_cases hi : M i = b <;> simp [keep,hi]

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
