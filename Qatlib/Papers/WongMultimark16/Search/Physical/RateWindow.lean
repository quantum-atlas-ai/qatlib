/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FinalPulse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rate windows measured against the physical time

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

/-- A rate within o(M^(-3/2)) of a/M. -/
def Tuned (a : ℝ) (g : ℕ → ℝ) :=
  Tendsto (fun m : ℕ => Real.sqrt m * ((m:ℝ)*g m-a)) atTop (𝓝 0)

variable {g : ℕ → ℝ}

/-- Every fixed next-order coefficient lies in the rate window. -/
theorem tuned_second_order (a b : ℝ) : Tuned a (fun m => a/m + b/(m:ℝ)^2) := by
  have hs : Tendsto (fun m => b * ρ m) atTop (𝓝 0) := by
    simpa using rho_limit.const_mul b
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have he : (m:ℝ) * (a/m + b/(m:ℝ)^2)-a = b/m := by
    field_simp
    ring
  rw [he,← size_rho]
  field_simp

/-- Exact choice of the leading rate. -/
theorem tuned_center (a : ℝ) : Tuned a (fun m => a/m) := by
  simpa using tuned_second_order a 0

/-- The dimensionless rate Mg tends to the selected center. -/
theorem Tuned.scaled (hg : Tuned a g) :
    Tendsto (fun m : ℕ => (m:ℝ)*g m) atTop (𝓝 a) := by
  unfold Tuned at hg
  have he := (rho_limit.mul hg).add_const a
  rw [zero_mul,zero_add] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [← mul_assoc,mul_comm (ρ m),sqrt_rho hm,one_mul,sub_add_cancel]

/-- The product of the rate with √M vanishes. -/
theorem Tuned.short (hg : Tuned a g) :
    Tendsto (fun m : ℕ => Real.sqrt m*g m) atTop (𝓝 0) := by
  have he := rho_limit.mul hg.scaled
  rw [zero_mul] at he
  exact he.congr (fun m => by rw [← mul_assoc,mul_comm (ρ m),size_rho])

/-- For the final stage the finite error vanishes throughout its stated window. -/
theorem Tuned.final_limit (hg : Tuned 1 g) (k : ℕ) :
    Tendsto (fun m => lastError m k (g m)) atTop (𝓝 0) := by
  have hs := hg.short.abs
  unfold Tuned at hg
  have ht := (hs.add hg.abs).const_mul (2 * Real.pi * ρ k)
  simp only [abs_zero,zero_add,mul_zero] at ht
  apply ht.congr
  intro m
  simp only [lastError,lastTime,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

/-- Convert a vanishing probability error into a limiting statement. -/
theorem converges {f e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ m in atTop, |f m - 1| ≤ e m) : Tendsto f atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    (by simpa only [Real.norm_eq_abs] using h) he

/-- A single pulse succeeds even when the endpoints of all the marks
are allowed to vary with M. -/
theorem all_active {f : (m : ℕ) → Finset (Vertex m)} (hk : 0 < k)
    (hf : ∀ᶠ m in atTop, Layout Finset.univ (f m) k) (hg : Tuned 1 g) :
    Tendsto (fun m => chance (f m) (walk (generator (f m) (g m))
      (lastTime m k) (start m))) atTop (𝓝 1) := by
  have he := (hg.final_limit k).const_mul 2
  rw [mul_zero] at he
  apply converges he
  filter_upwards [hf,eventually_gt_atTop 0] with m h hm
  exact one_pulse h hm hk _

end Qatlib.Papers.WongMultimark16.Search.Physical
