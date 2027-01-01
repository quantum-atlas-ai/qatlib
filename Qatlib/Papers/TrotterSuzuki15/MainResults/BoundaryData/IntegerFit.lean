/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.CutoffLimit
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Realizing large segment counts with an integer occupation cutoff
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Obstruction
open Population
variable {α β D E η δ : ℝ} {r : ℕ}


/-- Converting a real cutoff to the next integer costs at
most a factor of two once the real cutoff is at least one. -/
theorem ceil_power (ha : 0 < α) (hx : 1 ≤ x) :
    x^α ≤ (⌈x⌉₊:ℝ)^α ∧ (⌈x⌉₊:ℝ)^α ≤ 2^α*x^α := by
  have hp := zero_lt_one.trans_le hx
  rw [← Real.mul_rpow (by norm_num) hp.le]
  exact ⟨Real.rpow_le_rpow hp.le (Nat.le_ceil _) ha.le,
    Real.rpow_le_rpow (by positivity) ((Nat.ceil_lt_add_one hp.le).le.trans (by linarith)) ha.le⟩

/-- An interval of requested accuracies, bounded away from
zero, absorbs the integer rounding of the occupation cutoff. -/
theorem choose_accuracy (ha : 0 < α) (hb : 0 < β) (hD : 0 < D) (hr : 0 < R)
    (hδ : 0 < δ) (he : 0 < E) (hs : 2^α*δ^β = E^β)
    (hx : 1 ≤ x) (hi : x^α = R*δ^β/D) :
    ∃ ε : ℝ, δ ≤ ε ∧ ε ≤ E ∧ D*(⌈x⌉₊:ℝ)^α/ε^β = R := by
  obtain ⟨hl,hu⟩ := ceil_power ha hx
  have ht : 0 < (⌈x⌉₊:ℝ) := lt_of_lt_of_le (zero_lt_one.trans_le hx) (Nat.le_ceil _)
  let b := D*(⌈x⌉₊:ℝ)^α/R
  have bp : 0 < b := by unfold b;positivity
  have h₁ : δ^β ≤ b := by
    rw [hi,div_le_iff₀ hD] at hl
    unfold b
    rw [le_div_iff₀ hr]
    linarith
  have h₂ : b ≤ E^β := by
    unfold b
    rw [div_le_iff₀ hr,← hs]
    refine (mul_le_mul_of_nonneg_left hu hD.le).trans_eq ?_
    rw [hi]
    field_simp
  let ε := b^(β⁻¹)
  have hε : 0 < ε := by unfold ε;positivity
  have hε' : ε^β = b := Real.rpow_inv_rpow bp.le hb.ne'
  refine ⟨ε,(Real.rpow_le_rpow_iff hδ.le hε.le hb).mp (by rwa [hε']),
    (Real.rpow_le_rpow_iff hε.le he.le hb).mp (by rwa [hε']),?_⟩
  rw [hε',div_eq_iff bp.ne']
  unfold b
  field_simp

/-- Every sufficiently large integer r can be realized
exactly as a power-law demand at some arbitrarily large
integral cutoff and a tolerance in one fixed compact interval. -/
theorem integer_fit (ha : 0 < α) (hb : 0 < β) (hD : 0 < D) (he : 0 < E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∀ᶠ r : ℕ in atTop,
      ∃ (m : ℕ) (ε : ℝ), N ≤ m ∧ δ ≤ ε ∧ ε ≤ E ∧ D*(m:ℝ)^α/ε^β = (r:ℝ) := by
  let δ := (E^β/2^α)^(β⁻¹)
  have hδ : 0 < δ := by unfold δ;positivity
  have hs : 2^α*δ^β = E^β := by
    rw [show δ^β = E^β/2^α from Real.rpow_inv_rpow (by positivity) hb.ne',
      mul_div_cancel₀ _ (by positivity)]
  let F := fun r : ℕ => ((r:ℝ)*δ^β/D)^(α⁻¹)
  have hf : Tendsto F atTop atTop := by
    unfold F
    simp only [div_eq_mul_inv]
    exact (tendsto_rpow_atTop (inv_pos.mpr ha)).comp
      ((tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < δ^β)).atTop_mul_const
        (inv_pos.mpr hD))
  refine ⟨δ,hδ,fun N => ?_⟩
  filter_upwards [eventually_gt_atTop 0,hf.eventually (eventually_ge_atTop 1),
    hf.eventually (eventually_ge_atTop (N:ℝ))] with r hr hx hn
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast hr
  obtain ⟨ε,h₁,h₂,h₃⟩ := choose_accuracy ha hb hD hr₀ hδ he hs hx
    (Real.rpow_inv_rpow (by positivity) ha.ne')
  exact ⟨_,ε,Nat.cast_le (α := ℝ) |>.mp (hn.trans (Nat.le_ceil _)),h₁,h₂,h₃⟩

end Obstruction

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
