/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Scale
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gap order and approach of every selection of minimizing times

These statements distinguish two-sided order from the numerical coefficient
and the higher-order terms in equation (47).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X Y : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- The true minimum has the inverse cube-root order in equation (47). -/
theorem minimum_order :
    Asymptotics.IsTheta atTop bushGap (fun n : ℕ => (n:ℝ)^(-(1/3:ℝ))) := by
  obtain ⟨c,C,hc,_,he⟩ := inverse_cube_root
  constructor
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [he] with n h
    rw [Real.norm_of_nonneg (original_bush_positive n).le,
      Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
    exact h.2.1.trans h.2.2
  refine Asymptotics.IsBigO.of_bound c⁻¹ ?_
  filter_upwards [he] with n h
  rw [Real.norm_of_nonneg (original_bush_positive n).le,
    Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _),le_inv_mul_iff₀ hc]
  exact h.1

/-- With the interpolation time held fixed at the split, the same order holds. -/
theorem split_order :
    Asymptotics.IsTheta atTop (fun n => bushGapAt n critical)
      (fun n : ℕ => (n:ℝ)^(-(1/3:ℝ))) := by
  obtain ⟨c,C,hc,_,he⟩ := inverse_cube_root
  constructor
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [he] with n h
    rw [Real.norm_of_nonneg ((original_bush_positive n).le.trans h.2.1),
      Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
    exact h.2.2
  refine Asymptotics.IsBigO.of_bound c⁻¹ ?_
  filter_upwards [he] with n h
  rw [Real.norm_of_nonneg ((original_bush_positive n).le.trans h.2.1),
    Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _),le_inv_mul_iff₀ hc]
  exact h.1.trans h.2.1

/-- Every selection of minimizing interpolation times has the stated
displacement bound, with no uniqueness requirement. -/
theorem time_order (hs : ∀ᶠ n in atTop, S n ∈ Set.Icc (0:ℝ) 1 ∧
    bushGapAt n (S n) = bushGap n) :
    Asymptotics.IsBigO atTop (fun n => S n-critical)
      (fun n : ℕ => (n:ℝ)^(-(2/3:ℝ))) := by
  obtain ⟨C,_,he⟩ := location
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [he,hs] with n h hv
  rw [Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _),Real.norm_eq_abs]
  exact h _ hv.1 hv.2

/-- Any minimizing time sequence converges to the same bifurcation point. -/
theorem time_limit (hs : ∀ᶠ n in atTop, S n ∈ Set.Icc (0:ℝ) 1 ∧
    bushGapAt n (S n) = bushGap n) : Tendsto S atTop (𝓝 critical) := by
  have ht : Tendsto N atTop atTop :=
    tendsto_atTop_mono (show ∀ n : ℕ, (n:ℝ) ≤ N n from fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : Tendsto core atTop (𝓝 0) := by
    have hv := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht).rpow_const
      (by right; positivity : (0:ℝ) ≠ 0 ∨ 0 ≤ ((3:ℕ):ℝ)⁻¹)
    rw [zero_rpow (by positivity)] at hv
    exact hv
  obtain ⟨C,_,he⟩ := minimizers
  have hu := (hc.pow 2).const_mul C
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hu
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ((he.and hs).mono fun n h => by rw [Real.dist_eq];exact h.1 _ h.2.1 h.2.2) hu

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
