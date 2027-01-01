/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FirstPulse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A sufficient tuning window covering all two-mark configurations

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

/-- Admissible first-stage rates eventually lie in the bounded interval
used for the finite estimates. -/
theorem Tuned.near (hg : Tuned (firstCenter k) g) (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, Near k (m*g m) := by
  have h₀ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 3/2 < firstCenter k := by unfold firstCenter; linarith
  have h₂ : firstCenter k < (k:ℝ)+2 := by unfold firstCenter; linarith
  filter_upwards [hg.scaled.eventually_const_lt h₁,hg.scaled.eventually_lt_const h₂]
    with m hl hr
  exact ⟨hl.le,hr.le⟩

/-- The ordinary dimensionless detuning vanishes. -/
theorem Tuned.mismatch (hg : Tuned a g) :
    Tendsto (fun m : ℕ => |(m:ℝ)*g m-a|) atTop (𝓝 0) := by
  simpa only [sub_self,abs_zero] using (hg.scaled.sub_const a).abs

/-- The forward residual integrated over the first pulse vanishes. -/
theorem Tuned.in_limit (hg : Tuned (firstCenter k) g) (p : ℕ) :
    Tendsto (fun m => inCost m p k (m*g m)) atTop (𝓝 0) := by
  have ha := (hg.mismatch.mul_const 2).mul_const (Real.sqrt p)
  have hb := rho_limit.mul_const (((k:ℝ)+2)*2*(2*Real.sqrt ((p:ℝ)*k)))
  have hc := rho_limit.mul_const (firstCenter k * rowCap p k)
  simpa only [inCost,zero_mul,zero_add] using (ha.add hb).add hc

/-- The remaining terms of the reverse equation vanish whenever the
dimensionless rate has the correct limit. -/
theorem remainder_limit (hg : Tendsto (fun m : ℕ => (m:ℝ)*g m) atTop (𝓝 (firstCenter k)))
    (p : ℕ) : Tendsto (fun m => remainderCost m p k (m*g m)) atTop (𝓝 0) := by
  have ha := rho_limit.mul_const (((k:ℝ)+2)*(Real.sqrt p+3*correctionCap p k))
  have hb := (((hg.sub_const (firstCenter k)).abs).mul_const (p:ℝ)).mul_const 2
  have hc := (rho_limit.pow 2).mul_const (firstCenter k*p*2*Real.sqrt ((p:ℝ)*k))
  simpa only [remainderCost,sub_self,abs_zero,zero_mul,zero_add,show (0:ℝ)^2 = 0 by norm_num]
    using (ha.add hb).add hc

/-- Paying the long evolution time leaves a vanishing reverse defect
under o(M^(-3/2)) detuning. -/
theorem Tuned.out_limit (hg : Tuned (firstCenter k) g) (p : ℕ) :
    Tendsto (fun m => outCost m p k (m*g m)) atTop (𝓝 0) := by
  have hr := remainder_limit hg.scaled p
  unfold Tuned at hg
  have he := ((hg.abs.const_mul ((k:ℝ)+2)).mul_const 2).mul_const (Real.sqrt p)
  simpa only [outCost,abs_zero,mul_zero,zero_mul,zero_add] using he.add hr

/-- This accounts for both endpoint errors and the full duration of the pulse. -/
theorem Tuned.first_limit (hg : Tuned (firstCenter k) g) (p : ℕ) :
    Tendsto (fun m => firstError m p k (m*g m)) atTop (𝓝 0) := by
  have ha := (rho_limit.pow 2).mul_const (1 + 2*Real.sqrt ((p:ℝ)*k))
  have hb := ((hg.in_limit p).add ((hg.out_limit p).const_mul (ρ p))).const_mul
    (Real.pi * ρ p / firstCenter k)
  have hc := (rho_limit.const_mul (ρ p)).mul_const (rowCap p k)
  simpa only [firstError,exchangeCost,zero_mul,mul_zero,zero_add,show (0:ℝ)^2 = 0 by norm_num]
    using (ha.add hb).add hc

end Qatlib.Papers.WongMultimark16.Search.Physical
