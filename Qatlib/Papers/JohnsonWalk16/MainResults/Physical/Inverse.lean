/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Duality
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform obstruction to successful off-resonant walks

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

/-- The scaled mismatch is nonnegative at arbitrary rates. -/
theorem detuning_nonneg (n : ℕ) (γ : ℝ) : 0 ≤ detuning n γ := by
  unfold detuning
  positivity

/-- The bound can be used for all times and rates, including negative ones. -/
theorem obstruction (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ) :
    detuning n γ * (‖outputState w γ t w‖ - ρ (n.choose 3)) ≤ 4 := by
  have hs := start_norm (show 3 ≤ n by omega)
  have hx : ‖outputState w γ t‖ = 1 := (walk_norm (hermitian w γ) t _).trans hs
  have hu : ‖companion w γ t‖ = 1 := (walk_norm (hermitian w γ) _ _).trans (ket_norm w)
  refine (test hn w γ t).trans ?_
  have h₀ := norm_inner_le_norm (𝕜:=ℂ) (start n 3) (outputState w γ t)
  have h₁ := norm_inner_le_norm (𝕜:=ℂ) (corrected w) (companion w γ t)
  rw [hs,hx] at h₀
  rw [hu] at h₁
  linarith only [h₀,h₁,corrected_bound hn w]

/-- A stronger bound that vanishes as the experiment becomes successful.
No lower bound on the size of the detuning is assumed. -/
theorem inverse_test (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ)
    (hs : 1/4 ≤ hit w γ t) :
    detuning n γ * (1/2 - ρ (n.choose 3)) ≤
      3 * (ρ (n.choose 3) + miss w γ t) + 2*ρ n := by
  have ha : 1/2 ≤ ‖outputState w γ t w‖ := by
    change 1/4 ≤ ‖outputState w γ t w‖^2 at hs
    nlinarith only [hs,norm_nonneg (outputState w γ t w)]
  have hc := companion_overlap hn w γ t
  have he := mul_le_mul_of_nonneg_right ha (norm_nonneg (companion w γ t w))
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right ha _) (detuning_nonneg _ _)).trans
    ((test hn w γ t).trans ?_)
  linarith only [he,hc,corrected_overlap hn w γ t,start_overlap hn w γ t]

/-- A sufficiently large graph has initial marked amplitude at most a quarter
and at most the inverse square root of n. -/
theorem overlap_bounds (hn : 16 ≤ n) :
    ρ (n.choose 3) ≤ 1/4 ∧ ρ (n.choose 3) ≤ ρ n := by
  have h : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hp := rho_pos (m:=n) (by omega)
  have he : ρ (n.choose 3) ≤ ρ n/4 := by
    refine (overlap_le (by omega : 6 ≤ n)).trans ?_
    rw [div_le_iff₀ (by linarith : (0:ℝ) < n)]
    linarith only [mul_le_mul_of_nonneg_left h hp.le]
  constructor <;> linarith only [he,hp,rho_le (m:=n) (by omega)]

/-- A finite necessary precision bound for reaching any given high success
threshold, with no constraint on the chosen observation time. -/
theorem inverse (hn : 16 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ)
    (hs : 1/4 ≤ hit w γ t) :
    detuning n γ ≤ 20*ρ n + 12*miss w γ t := by
  obtain ⟨h₀,h₁⟩ := overlap_bounds hn
  have h₂ := mul_le_mul_of_nonneg_left h₀ (detuning_nonneg n γ)
  linarith only [h₂,h₁,inverse_test (by omega) w γ t hs]

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
