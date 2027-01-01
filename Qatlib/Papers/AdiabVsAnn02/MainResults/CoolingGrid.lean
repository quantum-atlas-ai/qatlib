/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CoolingProfile
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The uniform cost expansion on the physical lattice

The exponent in Eq. (27) is allowed to be real. A common remainder
constant for all weights makes the normalized errors uniformly small.
Ceilings of fixed fractions of n are legitimate layers approaching
the prescribed points, including either boundary.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier

open Filter Real Set
open scoped Topology
variable {H : ℕ → ℕ → ℝ} {g : ℝ → ℝ} {r a ε : ℝ}

/-- The remainder in Eq. (27), uniform in the physical weights
0 through n for all sufficiently large n. -/
def Expansion (H : ℕ → ℕ → ℝ) (r : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ w ≤ n,
    |H n w-(n:ℝ)^r*g ((w:ℝ)/n)| ≤ C*(n:ℝ)^(r-1)

/-- Actual normalized cost of a finite problem. -/
def normalized (H : ℕ → ℕ → ℝ) (r : ℝ) (n w : ℕ) := H n w/(n:ℝ)^r

/-- The normalized error is eventually uniformly smaller than
any fixed positive tolerance. -/
theorem Expansion.uniform (he : Expansion H r g) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w ≤ n, |normalized H r n w-g ((w:ℝ)/n)| < ε := by
  obtain ⟨C,_,h⟩ := he
  have hl : ∀ᶠ n : ℕ in atTop, C/ε < n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [h,hl,eventually_ge_atTop 1] with n hn hC hp
  intro w hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hp
  have hb := rpow_pos_of_pos hn' r
  have hh := hn w hw
  rw [rpow_sub_one hn'.ne'] at hh
  have hu : C/(n:ℝ) < ε := by
    rw [div_lt_iff₀ hn']
    linarith only [(div_lt_iff₀ hε).mp hC]
  have h₁ : normalized H r n w-g ((w:ℝ)/n) =
      (H n w-(n:ℝ)^r*g ((w:ℝ)/n))/(n:ℝ)^r := by
    rw [normalized,sub_div,mul_div_cancel_left₀ _ hb.ne']
  rw [h₁,abs_div,abs_of_pos hb]
  refine (div_le_div_of_nonneg_right hh hb.le).trans_lt ?_
  rw [mul_div_assoc',div_right_comm,mul_div_cancel_right₀ _ hb.ne']
  exact hu

/-- The rounded-up layer of a prescribed fraction. -/
def grid (a : ℝ) (n : ℕ) := ⌈a*n⌉₊

/-- The rounded layer is a valid physical weight. -/
theorem grid_le (ha : a ≤ 1) (n : ℕ) : grid a n ≤ n :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) ha)

/-- The grid choice preserves the closed left endpoint of a band. -/
theorem grid_lower (a : ℝ) {n : ℕ} (hn : 0 < n) :
    a ≤ (grid a n:ℝ)/n :=
  (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr (Nat.le_ceil _)

/-- The normalized grid points converge to their specified fraction. -/
theorem grid_limit (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (grid a n:ℝ)/n) atTop (𝓝 a) :=
  (tendsto_nat_ceil_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop

/-- The normalized grid energy converges to the continuum value
at any continuity point in the physical interval. -/
theorem grid_energy (he : Expansion H r g) (ha : a ∈ Icc (0:ℝ) 1)
    (hc : ContinuousWithinAt g (Icc (0:ℝ) 1) a) :
    Tendsto (fun n => normalized H r n (grid a n)) atTop (𝓝 (g a)) := by
  have ht : Tendsto (fun n : ℕ => (grid a n:ℝ)/n) atTop (𝓝[Icc (0:ℝ) 1] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨grid_limit ha.1,?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast grid_le ha.2 n)⟩
  have h := hc.tendsto.comp ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he.uniform (half_pos hε),
    Metric.tendsto_nhds.mp h _ (half_pos hε)] with n hn hm
  have h₁ := hn (grid a n) (grid_le ha.2 n)
  change dist (g ((grid a n:ℝ)/n)) (g a) < ε/2 at hm
  apply lt_of_le_of_lt (dist_triangle _ (g ((grid a n:ℝ)/n)) _)
  rw [Real.dist_eq]
  exact (add_lt_add h₁ hm).trans_eq (add_halves ε)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier
