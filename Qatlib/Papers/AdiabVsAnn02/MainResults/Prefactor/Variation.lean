/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Space-uniform bounds on the variation with interpolation time
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

/-- On the physical interval the same constant bounds the diagonal
cost and the two slopes that use it. -/
theorem profile_bounds (q : ℕ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |drift q u| ≤ bound q ∧ |gSym q u-2| ≤ bound q := by
  have h₀ := hu.1
  have h₁ := hu.2
  have h₂ := sub_nonneg.mpr h₁
  have h₃ : 1-u ≤ 1 := sub_le_self _ h₀
  have hv : gSym q u ≤ bound q := by
    unfold gSym bound
    calc
      _ ≤ 4*(q:ℝ)*1*1^2+4*(1:ℝ)^2*1+4/3*(1:ℝ)^3 := by gcongr
      _ ≤ _ := by linarith
  have hl := gSym_nonneg q (Nat.cast_nonneg _) u h₀ h₁
  have hb : 2 ≤ bound q := by unfold bound; linarith only [Nat.cast_nonneg (α := ℝ) q]
  unfold drift
  rw [abs_le,abs_le]
  obtain ⟨hk,ht⟩ := K_range u
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hv,hl,hb,hk,ht]

/-- Useful form for either slope comparison. -/
theorem multiply_distance (hd : dist s t ≤ a/n) (hu : |u| ≤ b) :
    |(s-t)*u| ≤ (a*b)/n := by
  rw [Real.dist_eq] at hd
  rw [abs_mul,mul_div_right_comm]
  exact mul_le_mul hd hu (abs_nonneg _) ((abs_nonneg _).trans hd)

/-- The potential changes little within the inverse-size window. -/
theorem potential_change (q : ℕ) (hd : dist s t ≤ a/n) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |V q s u-V q t u| ≤ (a*bound q)/n := by
  rw [affine q s t,add_sub_cancel_left]
  exact multiply_distance hd (profile_bounds q hu).1

/-- The diagonal comparison before inserting the finite correction. -/
theorem onsite_change (q : ℕ) (hd : dist s t ≤ a/n) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |ActionRate.onsite q s u-ActionRate.onsite q t u| ≤ (a*bound q)/n := by
  rw [show ActionRate.onsite q s u-ActionRate.onsite q t u = (s-t)*(gSym q u-2) by
    unfold ActionRate.onsite; ring]
  exact multiply_distance hd (profile_bounds q hu).2

/-- The difference of the leading bond at the two times. -/
theorem bond_change (hd : dist s t ≤ a/n) (hc : 0 < c) (hu : u ∈ band c) :
    |bond s u-bond t u| ≤ (a*2)/n := by
  rw [show bond s u-bond t u = (s-t)*(-(2*√(u*(1-u)))) by unfold bond; ring]
  apply multiply_distance hd
  rw [abs_neg,abs_of_nonneg (by positivity)]
  linarith only [(root_range hc hu).2]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
