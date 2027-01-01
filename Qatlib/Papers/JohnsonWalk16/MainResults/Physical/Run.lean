/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Window
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transfer under the actual Hamiltonian by two residual estimates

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

open CubicSpectrum

/-- The stopping time expressed in the actual number of vertices. -/
def clock (n : ℕ) := Real.pi / 2 * Real.sqrt (n.choose 3)

/-- The same time for every marked triple. -/
theorem clock_pos (hn : 6 ≤ n) : 0 < clock n := by
  have hp := count_pos (n:=n) (by omega)
  unfold clock
  positivity

/-- The only error in the first exchange equation comes from replacing the mark
by its short-range correction. -/
theorem residual_input (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ : ℝ) :
    ‖op (search w γ) (start n 3) - (refEnergy n 3 γ:ℂ) • start n 3 +
      (ρ (n.choose 3):ℂ) • corrected w‖ ≤ ρ (n.choose 3) * (2 * ρ n) := by
  have hp := rho_pos (m:=n.choose 3) (Nat.choose_pos (by omega))
  rw [← shifted_eval,start_action hn,neg_add_eq_sub,← smul_sub,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (correction hn w) hp.le

/-- The second residual involves only the relative detuning and the input overlap. -/
theorem residual_mark (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ : ℝ) :
    ‖op (search w γ) (corrected w) - (refEnergy n 3 γ:ℂ) • corrected w +
      (ρ (n.choose 3):ℂ) • start n 3‖ ≤ |γ / refRate n - 1| * 2 := by
  have hp := Nat.choose_pos (by omega : 3 ≤ n)
  rw [← shifted_eval,detuned hn]
  let q : ℝ := γ / refRate n
  have h : ((q-1:ℝ):ℂ) • ket w - (q:ℂ) • ((ρ (n.choose 3):ℂ) • start n 3)
      + (ρ (n.choose 3):ℂ) • start n 3 =
      ((q-1:ℝ):ℂ) • (ket w - (ρ (n.choose 3):ℂ) • start n 3) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one]
    module
  rw [h,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,ket_norm,start_norm (by omega),Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rho_pos hp),mul_one]
  linarith only [rho_le hp]

/-- The physical norm error at the stopping time, for every chosen rate. -/
theorem transfer (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ : ℝ) :
    ‖walk (search w γ) (clock n) (start n 3) -
      (phase (refEnergy n 3 γ) (clock n) * Complex.I) • corrected w‖ ≤
      2*Real.pi*(ρ n + detuning n γ) := by
  have hp := Nat.choose_pos (by omega : 3 ≤ n)
  have he₀ := residual_input hn w γ
  have he₁ := residual_mark hn w γ
  have ht : ρ (n.choose 3) * clock n = Real.pi / 2 := rho_clock hp
  have h := exchange (hermitian w γ) (clock_pos hn).le ht
    (he₀.trans (le_add_of_nonneg_right ((norm_nonneg _).trans he₁)))
    (he₁.trans (le_add_of_nonneg_left ((norm_nonneg _).trans he₀)))
  refine h.trans_eq ?_
  unfold detuning
  have hr : clock n = Real.pi / 2 * Real.sqrt (n.choose 3) := rfl
  linear_combination 4 * ρ n * ht + 4 * |γ / refRate n - 1| * hr

/-- Born success at the original marked triple. There is no reduced-state
readout assumption. -/
theorem success (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ : ℝ) :
    |hit w γ (clock n) - 1| ≤ 4*Real.pi*(ρ n + detuning n γ) := by
  have hu := (walk_norm (hermitian w γ) (clock n) (start n 3)).trans (start_norm (by omega))
  have hc : ‖((phase (refEnergy n 3 γ) (clock n) * Complex.I) • corrected w) w‖ = 1 := by
    rw [PiLp.smul_apply,corrected_at,norm_smul,norm_mul,phase_norm,Complex.norm_I,norm_one]
    ring
  have hp := probability w hu hc le_rfl (transfer hn w γ)
  rw [one_pow] at hp
  exact hp.trans_eq (by ring)

/-- A finite error estimate at precisely the rate printed in equation (7). -/
theorem printed (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    |hit w (gammaC n) (clock n) - 1| ≤ 64*Real.pi*ρ n := by
  refine (success hn w (gammaC n)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left (drift_bound hn) Real.pi_pos.le]

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
