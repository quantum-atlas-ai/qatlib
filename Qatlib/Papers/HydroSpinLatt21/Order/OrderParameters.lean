/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# The instantaneous order parameters of a hydrodynamic spin lattice

Methods equations (3)–(5) normalize the signed spin observables by
their absolute weights and average the principal phase separation over
the selected adjacent pairs. The edge set lists each measured pair once.
-/

set_option autoImplicit false

namespace Qatlib.Papers.HydroSpinLatt21.Order

open scoped BigOperators

/-- The specific-spin magnetization of equation (3). -/
noncomputable def magnetization {ι : Type} [Fintype ι] (spin : ι → ℝ) : ℝ :=
  (∑ i, spin i) / ∑ i, |spin i|

/-- The normalized adjacent spin correlation of equation (4). -/
noncomputable def spinCorrelation {ι : Type} (edges : Finset (ι × ι)) (spin : ι → ℝ) : ℝ :=
  (∑ e ∈ edges, spin e.1 * spin e.2) / ∑ e ∈ edges, |spin e.1 * spin e.2|

/-- Any signed real sum normalized by its absolute weights has magnitude at most one. -/
private theorem weighted_sum_range {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    abs ((∑ i ∈ s, f i) / (∑ i ∈ s, |f i|)) ≤ 1 := by
  have hd : 0 ≤ ∑ i ∈ s, |f i| := Finset.sum_nonneg fun i _ => abs_nonneg (f i)
  by_cases hz : (∑ i ∈ s, |f i|) = 0
  · simp [hz]
  · rw [abs_div, abs_of_nonneg hd, div_le_iff₀ (lt_of_le_of_ne hd (Ne.symm hz)), one_mul]
    exact Finset.abs_sum_le_sum_abs _ _

/-- Equation (3) gives magnetization in the interval [-1, 1]. -/
theorem magnetization_range {ι : Type} [Fintype ι] (spin : ι → ℝ) :
    |magnetization spin| ≤ 1 := weighted_sum_range Finset.univ spin

/-- Equation (4) gives correlation in the interval [-1, 1]. -/
theorem correlation_range {ι : Type} (edges : Finset (ι × ι)) (spin : ι → ℝ) :
    |spinCorrelation edges spin| ≤ 1 :=
  weighted_sum_range edges (fun e => spin e.1 * spin e.2)

/-- The source splits co- and counter-rotating neighboring pairs by the sign of the spin product. -/
noncomputable def spinEdgeClass {ι : Type} (edges : Finset (ι × ι)) (spin : ι → ℝ)
    (co : Bool) : Finset (ι × ι) := by
  classical
  exact edges.filter fun e => if co then 0 < spin e.1 * spin e.2 else spin e.1 * spin e.2 < 0

/-- The signed angle used by equation (5) for each of the two spin-pair classes. -/
def signedPhase {ι : Type} (phase : ι → ℝ) (co : Bool) (edge : ι × ι) : ℝ :=
  if co then phase edge.1 - phase edge.2 else phase edge.1 + phase edge.2

/-- Equation (5) averages the absolute principal separation of adjacent phases. -/
noncomputable def meanPhase {ι : Type} (edges : Finset (ι × ι)) (spin phase : ι → ℝ)
    (co : Bool) : ℝ :=
  let group := spinEdgeClass edges spin co
  (∑ e ∈ group, Real.arccos (Real.cos (signedPhase phase co e))) / group.card

/-- When the signed differences are supplied in principal form, the angular
average is exactly the printed absolute-value formula. -/
theorem mean_phase_eq_source {ι : Type} (edges : Finset (ι × ι)) (spin phase : ι → ℝ)
    (co : Bool) (h : ∀ e ∈ spinEdgeClass edges spin co, |signedPhase phase co e| ≤ Real.pi) :
    meanPhase edges spin phase co =
      (∑ e ∈ spinEdgeClass edges spin co, |signedPhase phase co e|) /
        (spinEdgeClass edges spin co).card := by
  dsimp only [meanPhase]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  rw [← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (h e he)]

/-- For a nonempty measured class, its mean phase separation lies in [0, π]. -/
theorem mean_phase_range {ι : Type} (edges : Finset (ι × ι)) (spin phase : ι → ℝ)
    (co : Bool) (h : (spinEdgeClass edges spin co).Nonempty) :
    0 ≤ meanPhase edges spin phase co ∧ meanPhase edges spin phase co ≤ Real.pi := by
  let group := spinEdgeClass edges spin co
  have hc : 0 < (group.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => Real.arccos_nonneg _) hc.le
  · unfold meanPhase
    refine (div_le_iff₀ hc).2 ?_
    calc
      _ ≤ ∑ _ ∈ group, Real.pi := Finset.sum_le_sum fun i _ => Real.arccos_le_pi _
      _ = Real.pi * group.card := by simp [mul_comm]

end Qatlib.Papers.HydroSpinLatt21.Order
