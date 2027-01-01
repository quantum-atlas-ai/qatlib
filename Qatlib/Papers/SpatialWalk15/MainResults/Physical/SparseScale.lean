/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparseFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quantitative error scales on the sparse subsequence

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

/-- The small comparison parameter 1/m. -/
def small (m : ℕ) : ℝ := 1/m

/-- Its positivity is needed only on the tail. -/
theorem small_pos (hm : 0 < m) : 0 < small m := by unfold small; positivity

/-- The parameter tends to zero. -/
theorem small_limit : Tendsto small atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.const_div_atTop 1

/-- Translation from powers of the small parameter. -/
theorem small_pow (m k : ℕ) : small m ^ k = 1/(m:ℝ)^k := by
  rw [small,div_pow,one_pow]

/-- Principal uniform overlap on these orders. -/
theorem rho_order (m : ℕ) : ρ (order m) = small m^64 := by
  rw [small_pow,overlap_eq]

/-- A comparison used for all other integer scales. -/
theorem power_mono (hm : 0 < m) (hk : 1 ≤ k) : (m:ℝ) ≤ (m:ℝ)^k := by
  have hl : (1:ℝ) ≤ m := by exact_mod_cast hm
  simpa using pow_le_pow_right₀ hl hk

/-- There is room for all moment tests in this family. -/
theorem room : ∀ᶠ m in atTop, 4*(depth (order m):ℝ) ≤ scale (order m) (density m) := by
  filter_upwards [cutoff_bound,eventually_ge_atTop 4] with m hk hm
  have hh : (depth (order m):ℝ) ≤ m := by exact_mod_cast hk
  have ha : (4:ℝ) ≤ m := by exact_mod_cast hm
  rw [scale_eq (by omega : 0 < m),degree]
  exact le_trans (show 4*(depth (order m):ℝ) ≤ (m:ℝ)^2 by nlinarith)
    (pow_le_pow_right₀ (by linarith) (by decide))

/-- The operator deviation is at most m⁻⁷, a slightly loose power
bound retaining sufficient precision for the fourth-order residual. -/
theorem spread_bound : ∀ᶠ m in atTop, spread (order m) (density m) ≤ small m^7 := by
  filter_upwards [cutoff_bound,eventually_ge_atTop 64] with m hk hm
  have hh : (depth (order m):ℝ) ≤ m := by exact_mod_cast hk
  have ha : (64:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < m := by omega
  have hd := degree_pos hp
  rw [spread,scale_eq hp,div_le_iff₀ hd]
  apply (sq_le_sq₀ (by unfold width; positivity) (mul_nonneg
    (pow_nonneg (small_pos hp).le _) hd.le)).mp
  rw [width_sq _ hd.le,small_pow,degree]
  have he : (1/(m:ℝ)^7*(m:ℝ)^16)^2 = (m:ℝ)^2*(m:ℝ)^16 := by field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- Adding back the missing diagonal costs no more than the same
polynomial scale. -/
theorem radius_bound : ∀ᶠ m in atTop, radius (order m) (density m) ≤ 2*small m^7 := by
  filter_upwards [spread_bound,eventually_gt_atTop 0] with m hs hm
  have ha : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu : 1/(order m:ℝ) ≤ small m^7 := by
    rw [order_real,small_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ha (by decide))
  unfold radius
  linarith

/-- All comparisons below may be made with an arbitrarily small
positive value of 1/m. -/
theorem eventually_small (ha : 0 < a) :
    ∀ᶠ m in atTop, 0 < m ∧ 0 < small m ∧ small m ≤ a := by
  filter_upwards [eventually_gt_atTop 0,small_limit.eventually_le_const ha] with m hm hs
  exact ⟨hm,small_pos hm,hs⟩

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
