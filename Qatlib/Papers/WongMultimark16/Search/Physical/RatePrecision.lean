/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.TwoStage
public import Qatlib.Papers.WongMultimark16.Search.Physical.EarlyBlocks
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rate perturbations and the shared second-order energy correction

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {m k p : ℕ} {a b d t x g w γ u v : ℝ}


namespace Leading

/-- Error in the first dimensionless rate, divided by M^(-3/2).
This resolves changes of the energy center at the scale of the splitting. -/
def Expanded (a b : ℝ) (f : ℕ → ℝ) :=
  Tendsto (fun m : ℕ => Real.sqrt m*((m:ℝ)*(m*f m-a)-b)) atTop (𝓝 0)

/-- A uniform O(M^(-5/2)) bound around an arbitrary reference rate. -/
def Narrow (f h : ℕ → ℝ) :=
  ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, |(m:ℝ)^2*Real.sqrt m*(f m-h m)| ≤ C

/-- The printed little-o condition. -/
def Precise (f h : ℕ → ℝ) :=
  Tendsto (fun m : ℕ => (m:ℝ)^2*Real.sqrt m*(f m-h m)) atTop (𝓝 0)

variable {f h : ℕ → ℝ}

/-- Little-o implies the corresponding big-O bound. -/
theorem Precise.narrow (hf : Precise f h) : Narrow f h := by
  have he := Tendsto.abs hf
  rw [abs_zero] at he
  exact ⟨1,(he.eventually_lt_const zero_lt_one).mono fun _ h => h.le⟩

/-- Every rate expanded through second order satisfies the actual window. -/
theorem Expanded.tuned (hf : Expanded a b f) : Tuned a f := by
  have hs := ((rho_limit.pow 2).mul hf).add (rho_limit.mul_const b)
  simp only [mul_zero,zero_mul,zero_add] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [rho_sq,← size_rho]
  field_simp
  ring

/-- A perturbation of the printed little-o size preserves the expansion. -/
theorem Expanded.precise (hh : Expanded a b h) (hf : Precise f h) : Expanded a b f := by
  have hs := Tendsto.add hh hf
  rw [zero_add] at hs
  exact hs.congr fun m => by ring

/-- Even the printed constant-success tolerance suffices for limiting
unit success at the tabulated times. -/
theorem Narrow.tuned (hf : Narrow f h) (hh : Tuned a h) : Tuned a f := by
  obtain ⟨C,hC⟩ := hf
  have hz : Tendsto (fun m : ℕ => Real.sqrt m*((m:ℝ)*(f m-h m))) atTop (𝓝 0) := by
    have he := (rho_limit.pow 2).mul_const C
    rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at he
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ he
    filter_upwards [hC,eventually_gt_atTop (0:ℕ)] with m hm hp
    apply le_trans _ (mul_le_mul_of_nonneg_left hm (show 0 ≤ (ρ m)^2 by positivity))
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (show 0 ≤ (m:ℝ) by positivity),abs_of_nonneg (sq_nonneg (m:ℝ)),rho_sq]
    field_simp
    exact le_rfl
  have he := Tendsto.add hh hz
  rw [zero_add] at he
  exact he.congr fun m => by ring

/-- The third coefficient in the rate affects neither the center at
splitting scale nor the leading transfer. -/
theorem polynomial (a b c : ℝ) :
    Expanded a b (fun m => a/m + b/(m:ℝ)^2 + c/(m:ℝ)^3) := by
  have hs := rho_limit.mul_const c
  rw [zero_mul] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [← size_rho]
  field_simp
  ring

/-- The rates of A.3, A.4 and A.5 yield the shared shift +2d/M. -/
theorem truncated (d : ℝ) :
    Expanded 2 (-2*d) (fun m => rate d (1/m)/m) := by
  convert polynomial 2 (-2*d) (4*d^2) using 1
  funext m
  unfold rate
  ring

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
