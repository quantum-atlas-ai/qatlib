/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TruncationLoss
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.AbsentEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An interior sequence of edge probabilities tending to one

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
variable {n k r m : ℕ} {f g : ℕ → unitInterval} {p : unitInterval} {a b c d x t ε : ℝ}

/-- The stronger sufficient range used for the positive dynamics is
inside the original printed range. -/
theorem DenseRange.paper (h : DenseRange f) : PaperRange f := by
  filter_upwards [h.1,h.2.eventually_le_const zero_lt_one,
    log_order.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n hd ht hl hn
  rw [div_le_iff₀ hd,one_mul] at ht
  rw [div_le_iff₀ (by positivity : (0:ℝ)<n),show (3/2:ℝ) = 1+1/2 by norm_num,
    Real.rpow_add hl,Real.rpow_one,← Real.sqrt_eq_rpow,mul_comm (f n:ℝ),mul_comm (Real.log _)]
  have he : Real.log n ≤ (n:ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<n)]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt he) hl.le).trans ht

/-- Missing-edge probability n⁻³ at every positive size. -/
def almostClique (n : ℕ) : unitInterval :=
  ⟨1-ρ n^6,by
    constructor
    · by_cases h : 0 < n
      · exact sub_nonneg.mpr (pow_le_one₀ (rho_pos h).le (rho_le h))
      simp [Nat.eq_zero_of_not_pos h,ρ]
    exact sub_le_self _ (by positivity)⟩

/-- Explicit missing-edge scale in ordinary units. -/
theorem almostClique_eq (n : ℕ) :
    1-(almostClique n:ℝ) = 1/(n:ℝ)^3 := by
  change 1-(1-ρ n^6) = _
  rw [sub_sub_cancel,show 6 = 2*3 by decide,pow_mul,rho_sq,div_pow,one_pow]

/-- The chosen distribution does not collapse to a deterministic
graph at any finite order greater than one. -/
theorem interior (hn : 1 < n) : 0 < (almostClique n:ℝ) ∧ (almostClique n:ℝ) < 1 := by
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn
  have hu : 1 < (n:ℝ)^3 := one_lt_pow₀ hp (by decide)
  have he := almostClique_eq n
  constructor <;> linarith [(div_lt_one (by positivity : 0 < (n:ℝ)^3)).mpr hu,show 0 < 1/(n:ℝ)^3 by positivity]

/-- The interior sequence tends to one. -/
theorem almostClique_limit :
    Tendsto (fun n => (almostClique n:ℝ)) atTop (𝓝 1) := by
  change Tendsto (fun n => 1-ρ n^6) _ _
  simpa using (rho_limit.pow 6).const_sub 1

/-- The counterexample sequence meets the dense hypothesis. -/
theorem almostClique_dense : DenseRange almostClique := by
  constructor
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact mul_pos (by positivity) (interior hn).1
  have he := (constant_dense ⟨1,by constructor <;> norm_num⟩
    (by exact zero_lt_one)).2.div almostClique_limit (by norm_num)
  rw [zero_div] at he
  refine he.congr (fun n => ?_)
  change Real.sqrt n*Real.log n / ((n:ℝ)*1) / (almostClique n:ℝ) = _
  simp only [mul_one,scale,div_eq_mul_inv,mul_inv]
  ring

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
