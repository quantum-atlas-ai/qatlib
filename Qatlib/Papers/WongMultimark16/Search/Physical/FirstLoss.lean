/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FirstCeiling
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering the physical rate from the transfer bound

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

variable {g : ℕ → ℝ}

/-- Ordinary convergence suffices to estimate all errors in the upper bound. -/
theorem losses_vanish (hg : Tendsto (fun m : ℕ => (m:ℝ)*g m) atTop (𝓝 (firstCenter k)))
    (p : ℕ) : Tendsto (fun m => firstRemainder m p k (m*g m)) atTop (𝓝 0) := by
  have hd := (hg.sub_const (firstCenter k)).abs
  have ha := (hd.mul_const 2).mul_const (Real.sqrt p)
  have hb := rho_limit.mul_const (((k:ℝ)+2)*2*(2*Real.sqrt ((p:ℝ)*k)))
  have hc := rho_limit.mul_const (firstCenter k*rowCap p k)
  have hv := (((hd.const_mul ((k:ℝ)+2)).mul_const 2).mul_const (rowCap p k))
  have ho := ((remainder_limit hg p).add hv).const_mul (ρ p)
  simpa only [firstRemainder,rowLoss,inCost,sub_self,abs_zero,zero_mul,mul_zero,zero_add]
    using ((ha.add hb).add hc).add ho

/-- All the error terms vanish, even when the leading detuning does not. -/
theorem first_loss_limit (hg : Tendsto (fun m : ℕ => (m:ℝ)*g m) atTop (𝓝 (firstCenter k)))
    (p : ℕ) : Tendsto (fun m => firstLoss m p k (m*g m)) atTop (𝓝 0) := by
  have ha := ((rho_limit.pow 2).mul_const (1+2*Real.sqrt ((p:ℝ)*k))).const_mul 3
  have hb := (rho_limit.const_mul (ρ p)).mul_const (rowCap p k)
  have hc := (start_loss_limit p k).const_mul 2
  have hd := (losses_vanish hg p).const_mul (3/2*(Real.pi*ρ p/firstCenter k))
  simpa only [firstLoss,show (0:ℝ)^2 = 0 by norm_num,zero_mul,mul_zero,zero_add]
    using ((ha.add hb).add hc).add hd

/-- An open interval around the resonance contains all sufficiently large rates. -/
theorem eventually_near (hk : 0 < k)
    (hg : Tendsto (fun m : ℕ => (m:ℝ)*g m) atTop (𝓝 (firstCenter k))) :
    ∀ᶠ m : ℕ in atTop, Near k (m*g m) := by
  have h₀ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 3/2 < firstCenter k := by unfold firstCenter; linarith
  have h₂ : firstCenter k < (k:ℝ)+2 := by unfold firstCenter; linarith
  filter_upwards [hg.eventually_const_lt h₁,hg.eventually_lt_const h₂] with m hl hr
  exact ⟨hl.le,hr.le⟩

/-- Recover the physical mismatch from the dimensionless ratio. -/
theorem recover_rate (hp : 0 < p) (hb : Near k β) (m : ℕ) :
    firstRatio m p k β * (2*firstCenter k * Real.sqrt p) * (β-1) / β =
      Real.sqrt m * (β-firstCenter k) := by
  have hn := (firstCenter_pos k).ne'
  have hb₀ : 0 < β := by linarith [hb.one_lt]
  have ha : 0 < β-1 := sub_pos.mpr hb.one_lt
  unfold firstRatio markedWeight ρ
  field_simp

/-- The vanishing ratio forces a little-o error on the physical scale. -/
theorem first_ratio_limit (hp : 0 < p) (hk : 0 < k)
    (hg : Tendsto (fun m : ℕ => (m:ℝ)*g m) atTop (𝓝 (firstCenter k)))
    (hr : Tendsto (fun m => firstRatio m p k (m*g m)) atTop (𝓝 0)) :
    Tuned (firstCenter k) g := by
  have he := ((hr.mul_const (2*firstCenter k * Real.sqrt p)).mul (hg.sub_const 1)).div hg
    (firstCenter_pos k).ne'
  simp only [zero_mul,zero_div] at he
  apply he.congr'
  filter_upwards [eventually_near hk hg] with m hb
  exact recover_rate hp hb _

end Qatlib.Papers.WongMultimark16.Search.Physical
