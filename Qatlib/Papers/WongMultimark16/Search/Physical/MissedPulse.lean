/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CyclicSearch
public import Qatlib.Papers.WongMultimark16.Search.Physical.PairPacked
public import Qatlib.Papers.WongMultimark16.Search.Physical.FreeInput
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Staying at the uniform state when the Figure 6 rates are exchanged

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- Error to the original ray at the single-pulse time. -/
def stay (F : Finset (Vertex m)) (γ : ℝ) :=
  ‖walk (generator F γ) (Real.pi/2 * Real.sqrt m) (start m) -
    phase (-(m*γ)) (Real.pi/2 * Real.sqrt m) • start m‖

/-- An approximate uniform eigenstate with residual at most 6/M suffices. -/
theorem stay_bound (hm : 0 < m) (hx : ‖start m - x‖ ≤ 2*ρ m)
    (he : ‖shifted F γ x‖ ≤ 6*(ρ m)^2) :
    stay F γ ≤ (4+3*Real.pi)*ρ m := by
  have ht : 0 ≤ Real.pi/2*Real.sqrt m := by positivity
  rw [shifted_eq] at he
  have hh := generator_hermitian F γ
  have hu := propagate hh _ hx (approximate hh ht he)
  unfold stay
  refine (norm_sub_le_norm_sub_add_norm_sub _ (phase (-(m*γ)) (Real.pi/2*Real.sqrt m) • x)
    _).trans ?_
  rw [← smul_sub,phase_action,norm_sub_rev x]
  refine (add_le_add hu hx).trans_eq ?_
  linear_combination 3*Real.pi*ρ m * sqrt_rho hm

/-- A ray error controls the change in marked probability. -/
theorem stay_probability (hm : 0 < m) (F : Finset (Vertex m)) (γ : ℝ) :
    chance F (walk (generator F γ) (Real.pi/2*Real.sqrt m) (start m)) ≤
      2*stay F γ + ‖op (oracle F) (start m)‖ := by
  have he := chance_error F ((walk_norm (generator_hermitian F γ)
    (Real.pi/2*Real.sqrt m) (start m)).trans (start_norm hm))
    ((phase_action (-(m*γ)) (Real.pi/2*Real.sqrt m) (start m)).trans (start_norm hm))
    (le_refl (stay F γ))
  rw [chance_phase F _ (phase_norm _ _)] at he
  linarith only [(le_abs_self _).trans he,chance_norm F (start_norm hm)]

/-- When the packed case is run at 1/M, subtract the fully marked row. -/
theorem packed_wrong (hm : 0 < m) (hv : v.1 ≠ i) :
    stay (packed i v) (1/m) ≤ (4+3*Real.pi)*ρ m := by
  have ht : (ρ m)^2 ≤ ρ m := by nlinarith [rho_le hm,rho_pos hm]
  have hr := (rho_pos hm).le
  apply stay_bound hm (x := flat m - (ρ m:ℂ) • club i)
  · rw [sub_sub_eq_add_sub,add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [rho_norm hm,club_norm hm]
    linarith [flat_error hm]
  have he : shifted (packed i v) (1/m) (flat m - (ρ m:ℂ) • club i) =
      (ρ m:ℂ)^2 • ((ρ m:ℂ) • (column i - club i) - ket v) := by
    rw [map_sub,map_smul,shifted_act,shifted_act,packed_flat hv,flat_action,
      packed_club,club_action,← rho_sq,Complex.ofReal_pow]
    module
  rw [he,rho2_norm,mul_comm 6]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (sq_nonneg _)
  rw [rho_norm hm,ket_norm]
  have hi := mul_le_mul_of_nonneg_left (norm_sub_le (column i) (club i)) hr
  rw [column_norm hm,club_norm hm] at hi
  linarith [rho_le hm]

end Qatlib.Papers.WongMultimark16.Search.Physical
