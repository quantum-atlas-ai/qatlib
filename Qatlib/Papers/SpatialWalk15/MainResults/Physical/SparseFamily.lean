/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Crowding
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit sparse family inside the printed range

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε : ℝ}

/-- Graph order n=d⁸. Taking d=m¹⁶ keeps all comparison powers integral. -/
def order (m : ℕ) := m^128

/-- The degree scale np. -/
def degree (m : ℕ) := (m:ℝ)^16

/-- Independent edge probability d⁻⁷. -/
def density (m : ℕ) : unitInterval :=
  ⟨min 1 (1/(m:ℝ)^112),le_min zero_le_one (by positivity),min_le_left _ _⟩

/-- The graph order diverges. -/
theorem order_limit : Tendsto order atTop atTop :=
  tendsto_pow_atTop (by decide : 128 ≠ 0)

/-- The graph order is positive on the tail. -/
theorem order_pos (h : 0 < m) : 0 < order m := by unfold order; positivity

/-- A convenient real expression for the order. -/
theorem order_real (m : ℕ) : (order m:ℝ) = (m:ℝ)^128 := by
  rw [order,Nat.cast_pow]

/-- The degree scale diverges. -/
theorem degree_limit : Tendsto degree atTop atTop :=
  (tendsto_pow_atTop (by decide : 16 ≠ 0)).comp tendsto_natCast_atTop_atTop

/-- The degree scale is positive. -/
theorem degree_pos (h : 0 < m) : 0 < degree m := by unfold degree; positivity

/-- Evaluation of the edge probability. -/
theorem density_eq (hm : 0 < m) : (density m:ℝ) = 1/(m:ℝ)^112 := by
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact min_eq_right (by rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hp))

/-- The true np of the sampled law. -/
theorem scale_eq (hm : 0 < m) : scale (order m) (density m) = degree m := by
  rw [scale,density_eq hm,order_real,degree]
  field_simp

/-- Uniform preparation amplitude m⁻⁶⁴. -/
theorem overlap_eq (m : ℕ) : ρ (order m) = 1/(m:ℝ)^64 := by
  rw [ρ,order_real,show 128 = 64*2 by decide,pow_mul,Real.sqrt_sq (by positivity),one_div]

/-- A simple domination used for the integer cutoff and threshold. -/
theorem log_bound : ∀ᶠ m : ℕ in atTop, Real.log (order m) ≤ (m:ℝ)/2 := by
  have hu := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have ht : Tendsto (fun m : ℕ => Real.log m / (m:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one] using hu.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually_le_const
    (by norm_num : (0:ℝ)<1/256)] with m hm hs
  rw [div_le_iff₀ (by positivity : (0:ℝ)<m)] at hs
  rw [order_real,Real.log_pow]
  norm_num
  linarith

/-- The depth is eventually at most m. -/
theorem cutoff_bound : ∀ᶠ m in atTop, depth (order m) ≤ m := by
  filter_upwards [log_bound,order_limit.eventually depth_upper] with m hm hd
  have : (depth (order m):ℝ) ≤ m := by linarith
  exact_mod_cast this

/-- These are genuine instances satisfying p ≥ log^(3/2)(n)/n. -/
theorem paper_range :
    ∀ᶠ m in atTop, Real.log (order m)^(3/2:ℝ)/(order m:ℝ) ≤ (density m:ℝ) := by
  filter_upwards [log_bound,eventually_gt_atTop 0,
    order_limit.eventually (log_order.eventually (eventually_gt_atTop 0))] with m hl hm ht
  have hn := order_pos hm
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs : Real.sqrt (Real.log (order m)) ≤ m :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ)<order m),mul_comm (density m:ℝ),← scale,
    scale_eq hm,degree,show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add ht,
    Real.rpow_one,← Real.sqrt_eq_rpow]
  refine (mul_le_mul (show Real.log (order m) ≤ m by linarith) hs
    (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [← sq]
  exact pow_le_pow_right₀ hp (by decide)

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
