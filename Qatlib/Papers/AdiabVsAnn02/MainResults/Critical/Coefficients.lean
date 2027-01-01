/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.SymmetricLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuity of the positive single-well coefficients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- The half-angle distance is continuous at both ends of the physical interval. -/
theorem dev_limit (hu : Tendsto F U (𝓝 u)) (hz : Tendsto Z U (𝓝 z)) :
    Tendsto (fun n => dev (F n) (Z n)) U (𝓝 (dev u z)) :=
  hu.sqrt.sub (hz.mul (tendsto_const_nhds.sub hu).sqrt)

/-- The conversion factor is continuous for an interior position and
a nonnegative cotangent. -/
theorem factor_limit (hu : Tendsto F U (𝓝 u)) (hz : Tendsto Z U (𝓝 z))
    (hp : 0 < u) (hq : 0 ≤ z) :
    Tendsto (fun n => factor (F n) (Z n)) U (𝓝 (factor u z)) :=
  (tendsto_const_nhds.add (hz.pow 2)).div
    (hu.sqrt.add (hz.mul (tendsto_const_nhds.sub hu).sqrt))
    (add_pos_of_pos_of_nonneg (sqrt_pos.mpr hp) (mul_nonneg hq (sqrt_nonneg _))).ne'

/-- Preterminal symmetric critical value. -/
theorem symmetric_value_limit (hz : Tendsto Z U (𝓝 z)) :
    Tendsto (fun n => symmetricValue (Z n)) U (𝓝 (symmetricValue z)) :=
  (hz.mul ((hz.pow 2).add tendsto_const_nhds)).div
    ((tendsto_const_nhds.add (hz.pow 2)).const_mul 2) (by positivity)

/-- Continuity of the quartic prefactor in the half-angle coordinate. -/
theorem fourth_limit (hz : Tendsto Z U (𝓝 z)) (hp : 0 < z) :
    Tendsto (fun n => fourth (Z n)) U (𝓝 (fourth z)) :=
  ((((hz.pow 6).add ((hz.pow 4).const_mul 5)).add ((hz.pow 2).const_mul 3)).add
    tendsto_const_nhds).div (((hz.pow 2).const_mul 4).mul
      ((tendsto_const_nhds.add (hz.pow 2)).pow 2)) (by positivity)

/-- Continuity of the residual quadratic prefactor. -/
theorem second_limit (hz : Tendsto Z U (𝓝 z)) (hp : 0 < z) (ha : Tendsto A U (𝓝 a))
    (hb : Tendsto B U (𝓝 b)) :
    Tendsto (fun n => second (Z n) (A n) (B n)) U (𝓝 (second z a b)) :=
  (hb.mul ((((tendsto_const_nhds.add (hz.pow 4)).const_mul 2).mul ha).add
    ((hz.mul (tendsto_const_nhds.sub (hz.pow 4))).mul hb))).div
    (((hz.pow 3).const_mul 4).mul ((tendsto_const_nhds.add (hz.pow 2)).pow 2)) (by positivity)

/-- Both physical-coordinate coefficients are strictly positive at the well. -/
theorem Single.coefficients (h : Single s z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    0 < quarticScale s z u ∧ 0 < quadraticScale s z u := by
  have hh := conjugate_pos h.time (Set.Ioo_subset_Icc_self hu) h.value
  have ht := factor_pos hu h.pos.le
  have hp := fourth_pos h.pos
  have hv := second_pos ⟨h.pos,h.top⟩ (sqrt_pos.mpr hu.1) (sqrt_pos.mpr (sub_pos.mpr hu.2))
  have hc := sub_pos.mpr h.time.2
  unfold quarticScale quadraticScale
  constructor <;> positivity

/-- The two physical-coordinate multipliers converge jointly with the spin parameters. -/
theorem Single.continuous (h : Single s z) (hs : Tendsto S U (𝓝 s))
    (hz : Tendsto Z U (𝓝 z)) (ha : Tendsto F U (𝓝 u)) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n => quarticScale (S n) (Z n) (F n)) U (𝓝 (quarticScale s z u)) ∧
    Tendsto (fun n => quadraticScale (S n) (Z n) (F n)) U (𝓝 (quadraticScale s z u)) := by
  have hh := conjugate_limit hs ha (symmetric_value_limit hz)
  have ht := (conjugate_pos h.time (Set.Ioo_subset_Icc_self hu) h.value).ne'
  have hp := factor_limit ha hz hu.1 h.pos.le
  have hc := ((tendsto_const_nhds (x := 1) |>.sub hs).pow 2)
  exact ⟨((hc.mul (fourth_limit hz h.pos)).mul (hp.pow 4)).div hh ht,
    ((hc.mul (second_limit hz h.pos ha.sqrt (tendsto_const_nhds.sub ha).sqrt)).mul
      (hp.pow 2)).div hh ht⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
