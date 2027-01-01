/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PulseTimes
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Limit constants and orders of the physical running times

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

namespace Timing

/-- The long pulse in units of the three-quarter power of the vertex count. -/
theorem first_limit (p k : ℕ) :
    Tendsto (fun m => firstTime m p k/(quarter m)^3) atTop
      (𝓝 (Real.pi/2*ρ p/firstCenter k)) := by
  have he := (size_limit.pow 3).mul_const (Real.pi/2*ρ p/firstCenter k)
  rw [one_pow,one_mul] at he
  apply he.congr
  intro m
  rw [div_pow,pow_succ (Real.sqrt _),Real.sq_sqrt (Nat.cast_nonneg m),firstTime]
  ring

/-- The final or single pulse in units of the fourth root of the vertex count. -/
theorem last_limit (k : ℕ) :
    Tendsto (fun m => lastTime m k/quarter m) atTop (𝓝 (Real.pi/2*ρ k)) := by
  have he := size_limit.mul_const (Real.pi/2*ρ k)
  rw [one_mul] at he
  exact he.congr fun m => by unfold lastTime; ring

/-- The shorter term in the total cost does not change the leading constant. -/
theorem short_limit (k : ℕ) :
    Tendsto (fun m => lastTime m k/(quarter m)^3) atTop (𝓝 0) := by
  have he := ((size_limit.pow 3).mul (rho_limit.pow 2)).mul_const (Real.pi/2*ρ k)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [div_pow,pow_succ (Real.sqrt _),Real.sq_sqrt (Nat.cast_nonneg m),lastTime,rho_sq]
  field_simp

/-- Exact leading constant of the combined physical duration for arbitrary controls. -/
theorem elapsed_limit (p k : ℕ) (g h : ℕ → ℝ) :
    Tendsto (fun m => elapsed (both m p k (g m) (h m))/(quarter m)^3) atTop
      (𝓝 (Real.pi/2*ρ p/firstCenter k)) := by
  have he := (first_limit p k).add (short_limit k)
  rw [add_zero] at he
  exact he.congr fun m => by rw [← add_div,(durations _ _ _ _ _).2.1]

/-- The elapsed two-pulse time is Θ(N^(3/4)), for N the actual order. -/
theorem two_order (hp : 0 < p) (k : ℕ) (g h : ℕ → ℝ) :
    Asymptotics.IsTheta atTop (fun m => elapsed (both m p k (g m) (h m)))
      (fun m => (Fintype.card (Vertex m):ℝ) ^ (3/4:ℝ)) := by
  have ht := elapsed_limit p k g h
  simp_rw [(powers _).2] at ht
  have hz : 0 < Real.pi/2*ρ p/firstCenter k :=
    div_pos (mul_pos (by positivity) (rho_pos hp)) (firstCenter_pos _)
  exact (Asymptotics.isTheta_of_div_tendsto_nhds_ne_zero ht hz.ne').symm

/-- The elapsed one-pulse time is Θ(N^(1/4)). -/
theorem one_order (hk : 0 < k) (g : ℕ → ℝ) :
    Asymptotics.IsTheta atTop (fun m => elapsed (single m k (g m)))
      (fun m => (Fintype.card (Vertex m):ℝ) ^ (1/4:ℝ)) := by
  have ht := last_limit k
  have he : ∀ m, elapsed (single m k (g m)) = lastTime m k :=
    fun m => (durations m 1 k 1 (g m)).2.2.2
  simp_rw [(powers _).1,← he] at ht
  have hz : 0 < Real.pi/2*ρ k := mul_pos (by positivity) (rho_pos hk)
  exact (Asymptotics.isTheta_of_div_tendsto_nhds_ne_zero ht hz.ne').symm

end Timing

end Qatlib.Papers.WongMultimark16.Search.Physical
