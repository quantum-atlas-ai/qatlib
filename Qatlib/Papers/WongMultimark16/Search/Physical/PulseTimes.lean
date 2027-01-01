/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.TwoStage
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Schedule
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Schedules, physical costs and the actual size of the simplex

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

/-- The two actual intervals, in order. -/
def both (m p k : ℕ) (a b : ℝ) : List Pulse :=
  [(a,⟨firstTime m p k,firstTime_nonneg _ _ _⟩),
   (b,⟨lastTime m k,by unfold lastTime ρ; positivity⟩)]

/-- A single interval for the dense configurations. -/
def single (m k : ℕ) (γ : ℝ) : List Pulse :=
  [(γ,⟨lastTime m k,by unfold lastTime ρ; positivity⟩)]

/-- No preparation or additional step separates the two intervals. -/
theorem execute (F : Finset (Vertex m)) (p k : ℕ) (a b : ℝ) :
    run (generator F) (both m p k a b) (start m) = twoPulses F p k a b := rfl

/-- Single-interval execution on the entire graph. -/
theorem execute_one (F : Finset (Vertex m)) (k : ℕ) (γ : ℝ) :
    run (generator F) (single m k γ) (start m) =
      walk (generator F γ) (lastTime m k) (start m) := rfl

/-- Exact number of stages and elapsed evolution time. -/
theorem durations (m p k : ℕ) (a b : ℝ) :
    (both m p k a b).length = 2 ∧ elapsed (both m p k a b) =
      firstTime m p k + lastTime m k ∧
    (single m k b).length = 1 ∧ elapsed (single m k b) = lastTime m k := by
  simp [elapsed,charge,both,single]

/-- Fourth root of the physical vertex count. -/
def quarter (m : ℕ) := Real.sqrt (Real.sqrt (Fintype.card (Vertex m)))

/-- The square root form coincides with the fractional power of N. -/
theorem powers (m : ℕ) :
    quarter m = (Fintype.card (Vertex m):ℝ) ^ (1/4:ℝ) ∧
    (quarter m)^3 = (Fintype.card (Vertex m):ℝ) ^ (3/4:ℝ) := by
  have hx : 0 ≤ (Fintype.card (Vertex m):ℝ) := by positivity
  have he : quarter m = (Fintype.card (Vertex m):ℝ) ^ (1/4:ℝ) := by
    rw [quarter,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hx]
    norm_num
  refine ⟨he,?_⟩
  rw [he,← Real.rpow_natCast,← Real.rpow_mul hx]
  norm_num

/-- The ratio of √M to N^(1/4) with the finite-size correction. -/
theorem correction (hm : 0 < m) :
    quarter m = Real.sqrt m * Real.sqrt (Real.sqrt (1+1/(m:ℝ))) := by
  have he : (Fintype.card (Vertex m):ℝ) = (m:ℝ)^2*(1+1/m) := by
    rw [Simplex.card,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [quarter,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg m)]

/-- Leading constant one between the two normalizations. -/
theorem size_limit :
    Tendsto (fun m : ℕ => Real.sqrt m / quarter m) atTop (𝓝 1) := by
  have hz := tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)
  have hh := ((hz.const_add 1).sqrt.sqrt).inv₀ (by norm_num)
  norm_num only [add_zero,Real.sqrt_one,inv_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [correction hm]
  field_simp

end Timing

end Qatlib.Papers.WongMultimark16.Search.Physical
