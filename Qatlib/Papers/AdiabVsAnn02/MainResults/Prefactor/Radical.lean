/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform control of square roots on an interior weight interval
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

/-- A closed interval at a given distance from both endpoints. -/
def band (c : ℝ) := Set.Icc c (1-c)

/-- Every layer in the band is strictly interior. -/
theorem interior (hc : 0 < c) (hu : u ∈ band c) : u ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨hc.trans_le hu.1,hu.2.trans_lt (sub_lt_self _ hc)⟩

/-- A uniform lower bound keeps all divided differences regular. -/
theorem root_range (hc : 0 < c) (hu : u ∈ band c) :
    √(u*(1-u)) ∈ Set.Icc c 1 := by
  have hd := interior hc hu
  have hv : c ≤ 1-u := by linarith only [hu.2]
  have hh : c^2 ≤ u*(1-u) := by
    rw [sq]
    exact mul_le_mul hu.1 hv hc.le hd.1.le
  exact ⟨(le_sqrt hc.le ((sq_nonneg _).trans hh)).mpr hh,
    sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith only [sq_nonneg (u-1/2)]⟩⟩

private theorem small_increment (hc : 0 < c) (hu : u ∈ band c)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (hn : 0 < n) :
    √(u*(1-u)+v/n) ∈ Set.Icc (√(u*(1-u))) (√(u*(1-u))+(1/c)/n) := by
  obtain ⟨ha,hb⟩ := interior hc hu
  obtain ⟨hd,_⟩ := root_range hc hu
  have he : 0 ≤ u*(1-u) := mul_nonneg ha.le (sub_nonneg.mpr hb.le)
  have hh := (div_le_div_of_nonneg_right hv.2 (Nat.cast_nonneg n)).trans
    ((show 1/(n:ℝ) = ((1/c)/n)*c by field_simp).trans_le
      (mul_le_mul_of_nonneg_left hd (by positivity)))
  refine ⟨sqrt_le_sqrt (le_add_of_nonneg_right (div_nonneg hv.1 (Nat.cast_nonneg n))),?_⟩
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  nlinarith only [sq_sqrt he,hh,
    mul_nonneg (show 0 ≤ (1/c)/n by positivity) (sqrt_nonneg (u*(1-u))),
    sq_nonneg ((1/c)/n)]

/-- The exact finite multiplier and the lattice square root have a common
reciprocal error bound. Both edge directions satisfy the hypotheses. -/
theorem corrected_root (hc : 0 < c) (hu : u ∈ band c)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (hn : 1000000 ≤ n) :
    factor n*√(u*(1-u)+v/n) ∈
      Set.Icc (√(u*(1-u))-3/n) (√(u*(1-u))+(1/c)/n) := by
  have hp : 0 < n := by omega
  obtain ⟨h₁,h₂⟩ := small_increment hc hu hv hp
  obtain ⟨h₃,h₄⟩ := Tracking.factor_bounds hn
  have h₅ := (mul_le_of_le_one_right (sub_nonneg.mpr h₄)
    (root_range hc hu).2).trans (factor_loss hp)
  refine ⟨?_,(mul_le_of_le_one_left (sqrt_nonneg _) h₄).trans h₂⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (by linarith only [h₃] : 0 ≤ factor n))
  linarith only [h₅]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
