/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Uniform
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical overlap controls the change of success in time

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

/-- The shifted generator applied to the initial state has norm exactly
one over the square root of the vertex count at any rate. -/
theorem speed (hn : 2*k ≤ n) (w : JohnsonVertex n k) (γ : ℝ) :
    ‖op (shifted (search w γ) (refEnergy n k γ)) (start n k)‖ = ρ (n.choose k) := by
  have hp := Nat.choose_pos (show k ≤ n by omega)
  rw [start_action hn,norm_neg,norm_smul,ket_norm,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (rho_pos hp)]

/-- Removing the unmarked energy costs no probability. -/
theorem shifted_hit (w : JohnsonVertex n k) (γ t : ℝ) :
    hit w γ t =
      ‖walk (shifted (search w γ) (refEnergy n k γ)) t (start n k) w‖^2 := by
  rw [hit,shift_phase (search w γ) (refEnergy n k γ),PiLp.smul_apply,
    norm_smul,phase_norm,one_mul]

/-- The centered evolution is Lipschitz on every time interval, uniformly
in the jumping rate. -/
theorem time_forward (hn : 2*k ≤ n) (w : JohnsonVertex n k) (γ : ℝ) (hab : a ≤ b) :
    let K := shifted (search w γ) (refEnergy n k γ)
    ‖walk K b (start n k) - walk K a (start n k)‖ ≤ ρ (n.choose k) * (b-a) := by
  let K := shifted (search w γ) (refEnergy n k γ)
  have hh := shifted_hermitian (hermitian w γ) (refEnergy n k γ)
  exact norm_image_sub_le_of_norm_deriv_le_segment' (a := a) (b := b) (C := ρ (n.choose k))
    (fun s _ => (state_velocity K (start n k) s).hasDerivWithinAt) (by
      intro s _
      rw [norm_smul,norm_neg,Complex.norm_I,one_mul,walk_norm hh,speed hn]) b ⟨hab,le_rfl⟩

/-- Changing stopping time by a small fraction of the square root scale
has a small effect on the actual success probability. -/
theorem time_bound (hn : 2*k ≤ n) (w : JohnsonVertex n k) (γ a b : ℝ) :
    |hit w γ a - hit w γ b| ≤ 2 * (ρ (n.choose k) * |a-b|) := by
  let K := shifted (search w γ) (refEnergy n k γ)
  have hh := shifted_hermitian (hermitian w γ) (refEnergy n k γ)
  have hu (t : ℝ) : ‖walk K t (start n k)‖ = 1 :=
    (walk_norm hh _ _).trans (start_norm (by omega))
  have h : ‖walk K a (start n k) - walk K b (start n k)‖ ≤ ρ (n.choose k) * |a-b| := by
    rcases le_total b a with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact time_forward hn w γ h
    · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      exact time_forward hn w γ h
  rw [shifted_hit,shifted_hit]
  exact probability w (hu a) rfl ((PiLp.norm_apply_le _ w).trans_eq (hu b)) h

/-- A half-probability search requires time of order the square root
of the actual graph size, regardless of the rate. -/
theorem lower (hn : 2*k ≤ n) (hN : 4 ≤ n.choose k) (w : JohnsonVertex n k)
    (γ : ℝ) (ht : 0 ≤ t) (hs : 1/2 ≤ hit w γ t) :
    Real.sqrt (n.choose k) / 8 ≤ t := by
  have hp := rho_pos (m:=n.choose k) (by omega)
  have h₀ : hit w γ 0 ≤ 1/4 := by
    have hx : (4:ℝ) ≤ n.choose k := by exact_mod_cast hN
    rw [hit,walk,Qatlib.Foundations.PureStateMath.hamiltonianEvolution_zero,map_one]
    change ‖start n k w‖^2 ≤ _
    rw [start_at,Complex.norm_real,Real.norm_eq_abs,sq_abs,rho_sq]
    exact one_div_le_one_div_of_le (by norm_num) hx
  have h := (le_abs_self _).trans (time_bound hn w γ t 0)
  rw [sub_zero,abs_of_nonneg ht] at h
  have hy : 1 ≤ 8*(ρ (n.choose k)*t) := by linarith
  have hr : 0 < Real.sqrt (n.choose k) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [ρ,inv_mul_eq_div,← mul_div_assoc,le_div_iff₀ hr] at hy
  linarith

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
