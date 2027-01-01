/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weak limits tested on a dense domain

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- Uniformly bounded differences that converge weakly on the algebraic
domain also converge weakly against arbitrary completion vectors. -/
theorem extend_limit {ι : Type} {l : Filter ι} {G : ι → Completion D}
    (hc : 0 ≤ C) (hb : ∀ᶠ s in l, ‖G s‖ ≤ C)
    (hd : ∀ w : D, Tendsto (fun s => ⟪(w : Completion D), G s⟫) l (𝓝 0))
    (u : Completion D) : Tendsto (fun s => ⟪u, G s⟫) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨w,hw⟩ := Completion.denseRange_coe.exists_dist_lt u
    (show 0 < ε/2/(C+1) by positivity)
  change dist u (w : Completion D) < _ at hw
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hw
  filter_upwards [hb, Metric.tendsto_nhds.mp (hd w) (ε/2) (by positivity)] with s hs h
  simp only [dist_zero_right] at h ⊢
  have hp : ‖⟪u - (w : Completion D), G s⟫‖ < ε/2 :=
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (hs.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))).trans_lt hw
  rw [inner_sub_left] at hp
  linarith only [hp, h, norm_sub_norm_le ⟪u, G s⟫ ⟪(w : Completion D), G s⟫]

/-- On a closed interval a common weak derivative bound on domain
tests gives a bound on every domain-valued difference quotient. -/
theorem slope_bound {F d : ℝ → D} (hc : 0 ≤ C)
    (hb : ∀ s ∈ uIcc x y, ‖d s‖ ≤ C)
    (hd : ∀ w : D, ∀ s ∈ uIcc x y,
      HasDerivWithinAt (fun r => ⟪w, F r⟫) ⟪w, d s⟫ (uIcc x y) s)
    (ht : t ∈ uIcc x y) (ha : a ∈ uIcc x y) (hne : a ≠ t) :
    ‖slope F t a‖ ≤ C := by
  have hi : uIcc t a ⊆ uIcc x y := uIcc_subset_uIcc_iff_mem.mpr ⟨ht, ha⟩
  have he : ‖F a - F t‖ ≤ C * dist t a := by
    apply weak_arc hc
    intro w
    refine ⟨fun s => ⟪w, d s⟫, fun s hs => (hd w s (hi hs)).mono hi, ?_⟩
    intro s hs
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (hb s (hi hs)) (norm_nonneg w))
  rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  rwa [dist_comm, dist_eq_norm, mul_comm C] at he

/-- Difference quotient control transfers each derivative to a test
outside the common domain, including one-sided endpoint derivatives. -/
theorem extend_derivative {F d : ℝ → D} (hc : 0 ≤ C)
    (hb : ∀ s ∈ uIcc x y, ‖d s‖ ≤ C)
    (hd : ∀ w : D, ∀ s ∈ uIcc x y,
      HasDerivWithinAt (fun r => ⟪w, F r⟫) ⟪w, d s⟫ (uIcc x y) s)
    (ht : t ∈ uIcc x y) (u : Completion D) :
    HasDerivWithinAt (fun s => ⟪u, (F s : Completion D)⟫)
      ⟪u, (d t : Completion D)⟫ (uIcc x y) t := by
  let G := fun s => ((slope F t s - d t : D) : Completion D)
  let l := 𝓝[uIcc x y \ {t}] t
  have hG : ∀ᶠ s in l, ‖G s‖ ≤ C+C := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [show G s = _ from rfl, Completion.norm_coe]
    exact (norm_sub_le _ _).trans (add_le_add (slope_bound hc hb hd ht hs.1 hs.2) (hb t ht))
  have hz : ∀ w : D, Tendsto (fun s => ⟪(w : Completion D), G s⟫) l (𝓝 0) := by
    intro w
    have hh := (hasDerivWithinAt_iff_tendsto_slope.mp (hd w t ht)).sub_const ⟪w, d t⟫
    rw [sub_self] at hh
    simpa only [G, Completion.inner_coe, inner_sub_right, slope_def_module,
      inner_smul_right_eq_smul] using! hh
  have hh := (extend_limit (add_nonneg hc hc) hG hz u).add_const ⟪u, (d t : Completion D)⟫
  rw [zero_add] at hh
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simpa only [G, Completion.coe_sub, inner_sub_right, sub_add_cancel, slope_def_module,
    Completion.coe_smul, inner_smul_right_eq_smul] using! hh

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
