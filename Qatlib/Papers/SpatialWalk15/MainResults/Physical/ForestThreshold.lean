/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ForestScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cutoff, moment precision and the literal graph threshold

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)


/-- The graph order has logarithm bounded by m² eventually. -/
theorem log_nodes : ∀ᶠ m in atTop, Real.log (nodes m) ≤ (m:ℝ)^2 := by
  filter_upwards [Sparse.log_bound,eventually_gt_atTop 0] with m hh hm
  have ht : (nodes m:ℝ) = (Sparse.order m:ℝ)^(m+1) := by
    rw [nodes_real,Sparse.order_real,pow_mul]
  rw [ht,Real.log_pow,Nat.cast_add,Nat.cast_one]
  have hn : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  nlinarith

/-- The new sparse sequence satisfies the original inequality,
including the specified exponent 3/2. -/
theorem printed_range :
    ∀ᶠ m : ℕ in atTop, Real.log (nodes m)^(3/2:ℝ)/(nodes m:ℝ) ≤ (prob m:ℝ) := by
  filter_upwards [log_nodes,eventually_gt_atTop 0,
    nodes_limit.eventually (log_order.eventually (eventually_gt_atTop 0))] with m hl hm ht
  have hn := nodes_pos hm
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hs : Real.sqrt (Real.log (nodes m)) ≤ m := Real.sqrt_le_iff.mpr ⟨by positivity,hl⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ)<nodes m),mul_comm (prob m:ℝ),← scale,
    density_scale hm,degree,show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add ht,
    Real.rpow_one,← Real.sqrt_eq_rpow]
  refine (mul_le_mul hl hs (Real.sqrt_nonneg _) (sq_nonneg _)).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ hp (by decide)

/-- The moment cutoff is negligible compared with the degree scale. -/
theorem depth_room : ∀ᶠ m in atTop, 64*(depth (nodes m):ℝ) ≤ (m:ℝ)^4 ∧
    4*(depth (nodes m):ℝ) ≤ scale (nodes m) (prob m) := by
  filter_upwards [log_nodes,nodes_limit.eventually depth_upper,eventually_ge_atTop 12]
    with m hl hu hm
  have hp : (12:ℝ) ≤ m := by exact_mod_cast hm
  have he : 64*(depth (nodes m):ℝ) ≤ (m:ℝ)^4 := by
    have hx : 128 ≤ (m:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (m:ℝ))]
  rw [density_scale (by omega : 0 < m),degree]
  exact ⟨he,le_trans (by linarith [Nat.cast_nonneg (α := ℝ) (depth (nodes m))] :
    4*(depth (nodes m):ℝ) ≤ (m:ℝ)^4) (pow_le_pow_right₀ (by linarith) (by decide))⟩

/-- The simultaneous bound controls relative row fluctuations on
the desired m⁻⁶ scale. -/
theorem width_bound : ∀ᶠ m in atTop, spread (nodes m) (prob m) ≤ widthAt m := by
  filter_upwards [depth_room,eventually_gt_atTop 0] with m hh hm
  have hp := degree_pos hm
  have ht := small_pos hm
  rw [spread,density_scale hm,widthAt,div_le_iff₀ hp]
  apply (sq_le_sq₀ (by unfold width; positivity) (by positivity)).mp
  rw [width_sq _ hp.le]
  refine (mul_le_mul_of_nonneg_right hh.1 hp.le).trans_eq ?_
  rw [small_pow,degree]
  field_simp

/-- The uniform source amplitude is smaller than the same scale. -/
theorem uniform_small (hm : 0 < m) : ρ (nodes m) ≤ widthAt m := by
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [ρ,nodes_root,widthAt,small_pow,one_div]
  exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp (by omega)))

/-- The size of the error goes to zero. -/
theorem width_limit : Tendsto widthAt atTop (𝓝 0) := by
  unfold widthAt
  simpa only [zero_pow (by decide : 6 ≠ 0)] using small_limit.pow 6

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
