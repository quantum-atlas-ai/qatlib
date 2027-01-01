/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Run
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Defect
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# State transfer and a squared error in the actual measurement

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

/-- Explicit phase in the exact marked-state approximation. -/
def rotation (n : ℕ) (γ : ℝ) := phase (refEnergy n 3 γ) (clock n) * Complex.I

/-- The common energy alters only this unit scalar. -/
theorem rotation_norm (n : ℕ) (γ : ℝ) : ‖rotation n γ‖ = 1 := by
  rw [rotation,norm_mul,phase_norm,Complex.norm_I,one_mul]

/-- At the printed rate the entire state is close to a phase of the
marked ket, with a vanishing error uniform over all marked vertices. -/
theorem output (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    ‖walk (search w (gammaC n)) (clock n) (start n 3) - rotation n (gammaC n) • ket w‖ ≤
      (32*Real.pi+2) * ρ n := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (rotation n (gammaC n) • corrected w) _).trans ?_
  have ht := transfer hn w (gammaC n)
  rw [← smul_sub,norm_smul,rotation_norm,one_mul]
  have hc := correction hn w
  unfold rotation
  nlinarith only [ht,hc,mul_le_mul_of_nonneg_left (drift_bound hn) Real.pi_pos.le]

/-- A direct O(1/n) bound on measurement failure at time π√N/2. -/
theorem failure_bound (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    |hit w (gammaC n) (clock n) - 1| ≤ (32*Real.pi+2)^2 / (n:ℝ) := by
  have hu := (walk_norm (hermitian w (gammaC n)) (clock n) (start n 3)).trans
    (start_norm (by omega))
  have h := marked_failure w hu (rotation_norm n (gammaC n)) (output hn w)
  rwa [mul_pow,rho_sq,← mul_div_assoc,mul_one] at h

/-- No instance assumption is needed to guarantee a high success threshold. -/
theorem eventually_success (a : ℝ) (ha : a < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ w : JohnsonVertex n 3, a ≤ hit w (gammaC n) (clock n) := by
  have h := (tendsto_natCast_atTop_atTop.const_div_atTop
    ((32*Real.pi+2)^2)).eventually (gt_mem_nhds (by linarith : (0:ℝ) < 1-a))
  filter_upwards [h,eventually_ge_atTop 6] with n h₁ hn w
  have he := abs_le.mp (failure_bound hn w)
  linarith

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
