/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DecoratedSpectrum
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RegularCriterion
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A connected regular family in the stated spectral range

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

namespace Decoration

variable {δ₀ D : ℝ} {i j : V}
variable {q l : ℕ} {γ : ℝ}
open Function

/-- The vertex count is positive at positive alphabet sizes. -/
theorem size_pos (hq : 0 < q) : 0 < size q := by unfold size; positivity

/-- The regular criterion and the actual two-sided gap both hold,
with constants independent of q. -/
theorem gap (hq : 40 ≤ q) :
    ConnectedBand (graph q) (valency q) (17/18) ∧
      Gap (scaledGraph (graph q) (valency q)) (initial (Base q × Label)) (17/18) := by
  have hd : 0 < valency q := by unfold valency; omega
  exact regular_criterion (regular q) hd (by rw [card]; exact size_pos (by omega))
    (by norm_num) (by norm_num) (fun {_ _} => level_bound hq)

/-- Positive size and an elementary lower bound on the quantum time scale. -/
theorem size_lower (hq : 0 < q) : (q:ℝ)^4 ≤ Real.sqrt (size q) := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  rw [Real.le_sqrt (by positivity) (by positivity),size,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,← pow_mul]
  exact (pow_le_pow_right₀ hp (by decide : 4*2 ≤ 9)).trans
    (le_mul_of_one_le_right (by positivity) (by norm_num))

/-- The order grows unboundedly. -/
theorem size_limit : Tendsto size atTop atTop :=
  tendsto_atTop_mono (fun m => (Nat.le_self_pow (by decide : 9 ≠ 0) m).trans
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 7))) tendsto_id

/-- The cubic degree scale is negligible compared with √n. -/
theorem response_limit :
    Tendsto (fun q => 144*(valency q:ℝ)^3*ρ (size q)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (144*63^3))
  · filter_upwards [eventually_gt_atTop 0] with q hq
    have hp := rho_pos (size_pos hq)
    positivity
  filter_upwards [eventually_gt_atTop 0] with q hq
  have ht : (valency q:ℝ) ≤ 63*q := by rw [valency_eq hq]; linarith
  have hd : 0 < Real.sqrt (size q) := by have := size_pos hq; positivity
  rw [ρ,← div_eq_mul_inv,div_le_div_iff₀ hd (by positivity)]
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 3) (Nat.cast_nonneg (α := ℝ) q)
  linarith [size_lower hq]

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
