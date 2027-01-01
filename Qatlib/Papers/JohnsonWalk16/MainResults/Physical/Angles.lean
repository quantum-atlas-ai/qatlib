/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Projection
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Trial
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Controlling the two diagonal overlaps by the measured failure

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n : ℕ} {v w : JohnsonVertex n 3} {t γ E β δ ε a b : ℝ}

/-- Final state of the actual marked walk. -/
def outputState (w : JohnsonVertex n 3) (γ t : ℝ) :=
  walk (search w γ) t (start n 3)

/-- Image of the marked ket under exactly the same unitary. -/
def companion (w : JohnsonVertex n 3) (γ t : ℝ) :=
  walk (search w γ) t (ket w)

/-- An endpoint estimate for a unit test vector. The state outside the
mark contributes at most the square root of the failure probability. -/
theorem slice (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ) (u : Vec n 3)
    (hu : ‖u‖ = 1) :
    |‖⟪outputState w γ t,u⟫_ℂ‖ - ‖outputState w γ t w‖ * ‖u w‖| ≤ miss w γ t := by
  let x := outputState w γ t
  have hb := norm_inner_le_norm (𝕜:=ℂ) (tailState w x) u
  rw [hu,mul_one,show ‖tailState w x‖ = _ from tail_norm (by omega) w γ t] at hb
  rw [tailState,inner_sub_left] at hb
  have h := (abs_norm_sub_norm_le _ _).trans hb
  rw [inner_smul_left,ket_inner,norm_mul,RCLike.norm_conj] at h
  exact h

/-- The measured amplitude never exceeds one. -/
theorem amplitude_bound (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ) :
    ‖outputState w γ t w‖ ≤ 1 :=
  (PiLp.norm_apply_le _ _).trans_eq
    ((walk_norm (hermitian w γ) _ _).trans (start_norm (by omega)))

/-- High success forces the return amplitude on the initial state to be small. -/
theorem start_overlap (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ) :
    ‖⟪start n 3,outputState w γ t⟫_ℂ‖ ≤ ρ (n.choose 3) + miss w γ t := by
  have hp := rho_pos (m:=n.choose 3) (Nat.choose_pos (by omega))
  have h := (abs_le.mp (slice hn w γ t (start n 3) (start_norm (by omega)))).2
  rw [start_at,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at h
  rw [norm_inner_symm]
  linarith only [h,mul_le_mul_of_nonneg_right (amplitude_bound hn w γ t) hp.le]

/-- High success also suppresses the return from the marked direction. -/
theorem companion_overlap (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ) :
    ‖outputState w γ t w‖ * ‖companion w γ t w‖ ≤ ρ (n.choose 3) + miss w γ t := by
  have hp := rho_pos (m:=n.choose 3) (Nat.choose_pos (by omega))
  have hu : ‖companion w γ t‖ = 1 := (walk_norm (hermitian _ _) _ _).trans (ket_norm w)
  have h := (abs_le.mp (slice hn w γ t _ hu)).1
  rw [outputState,companion,invariant_inner (hermitian w γ),norm_inner_symm,ket_inner,
    start_at,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at h
  unfold outputState companion
  linarith

/-- Replacing the mark by the short-range correction changes the return
test by at most the norm error. -/
theorem corrected_overlap (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ) :
    ‖⟪corrected w,companion w γ t⟫_ℂ‖ ≤ ‖companion w γ t w‖ + 2 * ρ n := by
  have hu : ‖companion w γ t‖ = 1 := (walk_norm (hermitian w γ) _ _).trans (ket_norm w)
  have he := norm_inner_le_norm (𝕜:=ℂ) (corrected w - ket w) (companion w γ t)
  rw [hu,mul_one,inner_sub_left,ket_inner] at he
  linarith only [norm_sub_norm_le _ _ |>.trans he,correction hn w]

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
