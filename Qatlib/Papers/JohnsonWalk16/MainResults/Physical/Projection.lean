/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Stability
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Sum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Orthogonal decomposition at a measured subset

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n k d : ℕ} {v w : JohnsonVertex n k} {t γ E β δ ε a b : ℝ}

/-- Remove the single measured coordinate. -/
def tailState (w : JohnsonVertex n k) (x : Vec n k) := x - x w • ket w

/-- Squared norm of the state outside the chosen vertex. -/
theorem tail_square (w : JohnsonVertex n k) (x : Vec n k) (h : ‖x‖ = 1) :
    ‖tailState w x‖^2 = 1 - ‖x w‖^2 := by
  rw [tailState,norm_sub_rev,norm_sub_sq (𝕜:=ℂ),norm_smul,ket_norm,h,
    inner_smul_left,ket_inner,RCLike.re_to_complex]
  rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  ring

/-- The size of the unmarked component at time t. -/
def miss (w : JohnsonVertex n k) (γ t : ℝ) := Real.sqrt (1 - hit w γ t)

/-- A unit success probability leaves no amplitude elsewhere. -/
theorem at_one (w : JohnsonVertex n k) (x : Vec n k) (h : ‖x‖ = 1)
    (hp : ‖x w‖^2 = 1) : x = x w • ket w := by
  have hf : ‖tailState w x‖^2 = 0 := by rw [tail_square w x h,hp,sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hf))

/-- The error vector in the marked-direction projection has norm exactly
the square root of the failure probability. -/
theorem tail_norm (hn : k ≤ n) (w : JohnsonVertex n k) (γ t : ℝ) :
    ‖tailState w (walk (search w γ) t (start n k))‖ = miss w γ t := by
  have hx := (walk_norm (hermitian w γ) t (start n k)).trans (start_norm hn)
  rw [miss,hit,← tail_square w _ hx,Real.sqrt_sq (norm_nonneg _)]

/-- Images of two states retain their complex inner product. -/
theorem invariant_inner {H : Matrix (JohnsonVertex n k) (JohnsonVertex n k) ℂ}
    (hh : H.IsHermitian) (x y : Vec n k) (t : ℝ) :
    ⟪walk H t x,walk H t y⟫_ℂ = ⟪x,y⟫_ℂ := by
  let e : Vec n k →ₗᵢ[ℂ] Vec n k :=
    { (walk H t).toLinearMap with norm_map' := walk_norm hh t }
  exact e.inner_map_map x y

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
