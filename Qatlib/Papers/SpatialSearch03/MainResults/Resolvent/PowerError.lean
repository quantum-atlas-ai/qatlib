/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The finite-volume rate and angular limit in (34)

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- Exact quadrature can be placed at a scale comparable to any sufficiently
large side length, for an arbitrary power of the regularizer. -/
theorem choose_power (h : d*p+1 < n) :
    ∃ j : ℕ, 2^j*(d*p) < n ∧ n ≤ cutoff (d*p) j := by
  obtain ⟨j,hj,hu⟩ := choose_cutoff h
  exact ⟨j,lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ _)) hj,hu⟩

/-- The approximation error in (34) is O(n^(2p−d)), uniformly in n. -/
theorem regular_moment_error [NeZero n] (hp : 0 < p) (hd : 2*p < d)
    (hn : d*p+1 < n) :
    (n:ℝ)^(d-2*p) * |latticePower n d p - powerIntegral d p| ≤ 3*powerBudget d p := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨i,h,hu⟩ := choose_power hn
  have hl : powerMean d p i ≤ powerIntegral d p :=
    ge_of_tendsto (powerMean_limit hp hd)
      ((eventually_ge_atTop i).mono (fun _ hi => powerMean_mono d p hi))
  have hh : (n:ℝ)^(d-2*p) ≤ (cutoff (d*p) i : ℝ)^(d-2*p) := by gcongr
  have hx : 0 ≤ (n:ℝ)^(d-2*p) := by positivity
  have ha := (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hl)).trans
    (powerMean_tail hp hd i)
  have hb := power_grid_upper hp hd.le h
  have hc := power_grid_lower hp hd.le h hu
  have hf := mul_le_mul_of_nonneg_left hl hx
  rw [← abs_of_nonneg hx,← abs_mul,abs_le]
  constructor <;> linarith [powerBudget_ge d p]

/-- The discrete mean tends to I_{p,d} for every d > 2p. -/
theorem regular_moment_law (hp : 0 < p) (hd : 2*p < d) {η : ℝ} (he : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      |latticePower n d p - powerIntegral d p| < η := by
  obtain ⟨m,hm⟩ := exists_nat_gt (3*powerBudget d p / η)
  refine ⟨max m (d*p+2),?_⟩
  intro n hn inst
  have ht : 3*powerBudget d p / η < n :=
    hm.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
  have hs : d*p+1 < n := (le_max_right _ _).trans hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hu := regular_moment_error hp hd hs
  have hv : (n:ℝ) ≤ (n:ℝ)^(d-2*p) := le_self_pow₀ hn' (by omega)
  have hw := (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans hu
  exact lt_of_mul_lt_mul_left (hw.trans_lt ((div_lt_iff₀ he).mp ht)) (Nat.cast_nonneg n)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
