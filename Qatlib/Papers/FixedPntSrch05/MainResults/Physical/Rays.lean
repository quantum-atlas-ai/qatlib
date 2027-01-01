/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Rotation
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.JointMarginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two rays occupied by stopped and surviving vectors

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open Qatlib.Foundations.PureStateMath.Reflection
variable [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}

namespace Ensemble

/-- The unit direction just after reflection of a miss, whenever that
measurement outcome had a positive probability. -/
def post (M : I → Bool) (ψ : QState I) := diffuse ψ *ᵥ direction M false ψ

/-- The post-miss direction has norm one. -/
theorem post_unit (h : Normalized ψ) (hp : 0 < mass M false ψ) :
    Normalized (post M ψ) :=
  normalized_applyGate (diffuse_unitary h) (unit_direction hp)

/-- Surviving branches lie on one ray at every positive depth, with their
signed amplitude. The statement does not divide by a possibly zero weight. -/
theorem survivor (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    live M ψ (q+1) =
      ((gain M ψ^q * Real.sqrt (mass M false ψ) : ℝ) : ℂ) • post M ψ := by
  rw [iteration M h,Complex.ofReal_mul,mul_smul,post,← Matrix.mulVec_smul,restore]
  rfl

/-- Every first-positive outcome leaves the same marked direction,
including when the marked subspace has dimension larger than one. -/
theorem stopped_ray (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    ∃ a : ℝ, halt M ψ q = (a:ℂ) • direction M true ψ := by
  cases q with
  | zero => exact ⟨Real.sqrt (mass M true ψ),(restore M true ψ).symm⟩
  | succ j =>
    refine ⟨gain M ψ ^ j * (2 * mass M false ψ) * Real.sqrt (mass M true ψ),?_⟩
    rw [Complex.ofReal_mul,mul_smul,restore,halt,iteration M h,keep_smul]
    have he : keep M true (advance M ψ ψ) =
        ((2 * mass M false ψ : ℝ):ℂ) • keep M true ψ := by
      funext i
      cases hi : M i <;> simp [keep,hi,coordinates M h]
    rw [he,smul_smul]
    simp only [Complex.ofReal_mul]

omit [DecidableEq I] in
/-- An unnormalized real multiple of a unit vector contributes precisely
its mass times the corresponding pure density. -/
theorem ray_density (h : Normalized ψ) (a : ℝ) :
    outerProduct ((a:ℂ) • ψ) =
      (total ((a:ℂ) • ψ) : ℂ) • outerProduct ψ := by
  have ht : total ψ = 1 := h
  rw [scale,ht,mul_one]
  ext i j
  simp [outerProduct]
  ring

end Ensemble

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
