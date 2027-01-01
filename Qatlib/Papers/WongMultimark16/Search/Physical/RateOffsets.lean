/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.QuadraticRate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing the tabulated and corrected first-stage rates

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

namespace Leading

variable {f h : ℕ → ℝ} {u : (m : ℕ) → Finset (Vertex m)}

/-- The printed O(M^(-5/2)) requirement suffices even for unit limiting success. -/
theorem Narrow.success (hf : Narrow f h) (hh : Tuned (firstCenter k) h)
    (hu : Arranged p k u) (hp : 0 < p) (hk : 0 < k) :
    Tendsto (fun m => chance (u m) (twoPulses (u m) p k (f m) (1/m))) atTop (𝓝 1) :=
  hu.success hp hk (hf.tuned hh) (tuned_center 1)

/-- Two rates this close have coincident second coefficients whenever
those coefficients exist. -/
theorem Narrow.second (hf : Narrow f h) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*(f m-h m)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hf
  have he := rho_limit.mul_const C
  rw [zero_mul] at he
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ he
  filter_upwards [hC,eventually_gt_atTop (0:ℕ)] with m hh hm
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (rho_pos hm).le)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply le_of_eq
  calc
    _ = (Real.sqrt m*ρ m) * (|(m:ℝ)^2| * |f m-h m|) := by rw [sqrt_rho hm,one_mul]
    _ = _ := by ring

/-- The second coefficient is the signed leading difference from a/M. -/
theorem Expanded.second (hf : Expanded a b f) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*(f m-a/m)) atTop (𝓝 b) := by
  have he := (rho_limit.mul hf).add_const b
  rw [zero_mul,zero_add] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [← mul_assoc,mul_comm (ρ m),sqrt_rho hm,one_mul,sub_add_cancel]
  field_simp

/-- The two successful choices can be farther apart than the printed
tolerance, even when measured from the exact retained crossing. -/
theorem Expanded.separate (hf : Expanded (firstCenter k) b f) (hb : b ≠ 0)
    (hu : Arranged p k u) (hp : 0 < p) (hk : 0 < k) :
    Tendsto (fun m => chance (u m) (twoPulses (u m) p k (f m) (1/m))) atTop (𝓝 1) ∧
    Tendsto (fun m => chance (u m) (twoPulses (u m) p k (firstCenter k/m) (1/m)))
      atTop (𝓝 1) ∧ ¬ Narrow f (fun m => firstCenter k/m) := by
  refine ⟨hu.success hp hk hf.tuned (tuned_center _),hu.table hp hk,fun h => ?_⟩
  exact hb (tendsto_nhds_unique hf.second h.second)

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
