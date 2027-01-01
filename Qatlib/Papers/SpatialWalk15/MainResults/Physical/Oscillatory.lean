/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.MeanShift
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Restore
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Error propagation for the full time interval

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

open Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical (move stay move_weight stay_bound oscillation)

/-- The exchange coefficient has modulus at most one. -/
theorem move_bound (a t : ℝ) : ‖move a t‖ ≤ 1 := by
  rw [move,norm_div,Complex.norm_ofNat]
  have h := norm_sub_le (phase (-a) t) (phase a t)
  rw [phase_norm,phase_norm] at h
  linarith

/-- Approximate exchange of the two corrected vectors controls
the true time evolution from the uncorrected input. -/
theorem track_exchange (hh : H.IsHermitian) (ht : 0 ≤ t)
    (hx : ‖op H x + (a:ℂ) • y‖ ≤ η) (hy : ‖op H y + (a:ℂ) • x‖ ≤ η)
    (hs : ‖x-s‖ ≤ b) (hw : ‖y-w‖ ≤ b) :
    ‖walk H t s - (stay a t • s + move a t • w)‖ ≤ 3*b+2*t*η := by
  have he := oscillation hh ht hx hy
  have hx' : ‖s-x‖ ≤ b := by rwa [norm_sub_rev]
  have hu := propagate hh t hx' he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (stay a t • x + move a t • y) _).trans ?_
  have hv : ‖stay a t • x + move a t • y - (stay a t • s + move a t • w)‖ ≤ b+b := by
    rw [add_sub_add_comm,← smul_sub,← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (stay_bound _ _)).trans hs)
      ((mul_le_of_le_one_left (norm_nonneg _) (move_bound _ _)).trans hw)
  linarith

omit [DecidableEq V] in
/-- Stable recovery of a two-level probability, allowing nonzero
overlap between input and target. -/
theorem track_weight (hw : ‖w‖ = 1) (hx : ‖x‖ = 1)
    (hs : ‖⟪w,s⟫_ℂ‖ ≤ ε) (h : ‖x-(stay a t • s + move a t • w)‖ ≤ b) :
    |‖⟪w,x⟫_ℂ‖^2 - ‖move a t‖^2| ≤ 2*(b+ε) := by
  have hv := (norm_inner_le_norm (𝕜 := ℂ) w _).trans
    (show ‖w‖*‖x-(stay a t • s + move a t • w)‖ ≤ b by rwa [hw,one_mul])
  rw [inner_sub_right,inner_add_right,inner_smul_right,inner_smul_right,unit_inner hw,
    mul_one] at hv
  have hz : ‖stay a t * ⟪w,s⟫_ℂ‖ ≤ ε := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (stay_bound _ _)).trans hs
  have ht := norm_inner_le_norm (𝕜 := ℂ) w x
  rw [hw,hx,one_mul] at ht
  have hd := norm_sub_le_norm_sub_add_norm_sub ⟪w,x⟫_ℂ (stay a t * ⟪w,s⟫_ℂ + move a t)
    (move a t)
  rw [add_sub_cancel_right] at hd
  have he := (abs_norm_sub_norm_le _ _).trans (hd.trans (add_le_add hv hz))
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith [move_bound a t]) he (abs_nonneg _) (by norm_num)

/-- Probability for the sine-squared evolution, including an explicit
additive error estimate on the actual Hamiltonian dynamics. -/
theorem sine_curve (hh : H.IsHermitian) (ht : 0 ≤ t)
    (hx : ‖op H x + (ρ n:ℂ) • y‖ ≤ η) (hy : ‖op H y + (ρ n:ℂ) • x‖ ≤ η)
    (hs : ‖x-s‖ ≤ b) (hw : ‖y-w‖ ≤ b)
    (hu : ‖s‖ = 1) (hv : ‖w‖ = 1) (he : ‖⟪w,s⟫_ℂ‖ ≤ ε) :
    |‖⟪w,walk H t s⟫_ℂ‖^2 - Real.sin (t/Real.sqrt n)^2| ≤ 2*(3*b+2*t*η+ε) := by
  rw [← move_weight]
  exact track_weight hv ((walk_norm hh t s).trans hu) he
    (track_exchange hh ht hx hy hs hw)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
