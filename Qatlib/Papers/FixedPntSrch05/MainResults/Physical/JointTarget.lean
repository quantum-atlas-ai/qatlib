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
# Identifying the joint target with the prepared data direction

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

/-- The normalized joint target is the normalized prepared target direction
with an active ancilla, including the zero-vector convention at f=0. -/
theorem joint_hit (M : I → Bool) (ψ : QState I) :
    direction (select M) true (joint (coin (1/2)) ψ) =
      joint (Ket true) (direction M true ψ) := by
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (show (0:ℝ)<2 by norm_num)).ne'
  funext x
  rcases x with ⟨b,i⟩
  rw [direction, fraction,half_coin.2,Real.sqrt_mul (by norm_num)]
  cases b <;> cases hi : M i <;>
    simp [direction,joint,keep,coin,select,Ket,hi]
  rw [mul_assoc,mul_inv_cancel_left₀ hn]

/-- The joint initialization has positive real coefficients in its prepared plane. -/
theorem initialized (M : I → Bool) (h : Normalized ψ) :
    let φ := joint (coin (1/2)) ψ
    φ = (Real.sqrt ((1 - mass M false ψ)/2) : ℂ) • joint (Ket true) (direction M true ψ) +
      (Real.sqrt ((1 + mass M false ψ)/2) : ℂ) • direction (select M) false φ := by
  dsimp only
  rw [← half_joint M h,← initial_reject M h,← joint_hit]
  exact plane _ _

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
