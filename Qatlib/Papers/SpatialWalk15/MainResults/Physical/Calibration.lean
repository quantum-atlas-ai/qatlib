/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Prepare
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Admissible calibration and the leading transition amplitude

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}


/-- Multiplier of the free Hamiltonian. In the article this is 1+r. -/
def calibration (H : Matrix V V ℂ) (z : EuclideanSpace ℂ V) (ε : ℝ) :=
  form H z / (1-ε^2)

/-- Target overlap of the terminal direction. -/
def amplitude (H : Matrix V V ℂ) (z : EuclideanSpace ℂ V) :=
  form H z / ‖z‖

/-- Leading probability promised by Lemma 1. -/
def floorProb (c : ℝ) := (1-c)/(1+c)

/-- The leading probability is positive and at most one. -/
theorem floor_range (hc : 0 ≤ c) (hl : c < 1) : 0 < floorProb c ∧ floorProb c ≤ 1 :=
  ⟨div_pos (by linarith) (by positivity),(div_le_one (by positivity : 0 < 1+c)).mpr
    (by linarith)⟩

/-- Finite-size normalization of the calibration, including the small
mass absent from the sum over the remaining eigenspaces. -/
theorem Prepared.calibration_eq (h : Prepared H s w z c ε) :
    calibration H z ε * (1-ε^2) = form H z :=
  div_mul_cancel₀ _ (by rw [← h.mass]; exact (pow_pos h.positive.1 _).ne')

/-- Exact interval corresponding to the two endpoint rescalings. -/
theorem Prepared.interval (h : Prepared H s w z c ε) :
    1/(1+c) ≤ calibration H z ε ∧ calibration H z ε ≤ 1/(1-c) := by
  obtain ⟨h₁,h₂⟩ := h.gap.sandwich h.normal
  obtain ⟨hc,hl⟩ := h.gap.bounds
  unfold calibration
  rw [← h.mass,div_le_div_iff₀ (by positivity) (pow_pos h.positive.1 _),
    div_le_div_iff₀ (pow_pos h.positive.1 _) (sub_pos.mpr hl)]
  constructor <;> linarith

/-- The exact correction r in the interval printed in Supplement I. -/
theorem Prepared.correction (h : Prepared H s w z c ε) :
    -c/(1+c) ≤ calibration H z ε - 1 ∧ calibration H z ε - 1 ≤ c/(1-c) := by
  obtain ⟨hc,hl⟩ := h.gap.bounds
  have ha : -c/(1+c) = 1/(1+c)-1 := by field_simp; ring
  have hb : c/(1-c) = 1/(1-c)-1 := by
    have := sub_pos.mpr hl
    field_simp
    ring
  rw [ha,hb,sub_le_sub_iff_right,sub_le_sub_iff_right]
  exact h.interval

/-- The scale factor is bounded away from zero, even for small overlap. -/
theorem Prepared.half (h : Prepared H s w z c ε) : 1/2 ≤ calibration H z ε := by
  obtain ⟨hc,hl⟩ := h.gap.bounds
  exact le_trans ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)) h.interval.1

/-- The transfer amplitude is positive. -/
theorem Prepared.amp_pos (h : Prepared H s w z c ε) : 0 < amplitude H z := by
  apply div_pos _ h.positive.2
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr h.gap.bounds.2) (pow_pos h.positive.2 _))
    (h.gap.lower h.normal)

/-- The sharp probability constant follows from two different lower
bounds on the same quadratic form. -/
theorem Prepared.amp_sq (h : Prepared H s w z c ε) :
    (1-ε^2)*floorProb c ≤ (amplitude H z)^2 := by
  obtain ⟨hc,hl⟩ := h.gap.bounds
  have hp := sub_pos.mpr hl
  have hx : 0 < form H z := lt_of_lt_of_le
    (mul_pos hp (pow_pos h.positive.2 _)) (h.gap.lower h.normal)
  have hu := (h.gap.sandwich h.normal).1
  have ht := mul_le_mul hu (h.gap.lower h.normal) (by positivity)
    (by positivity : 0 ≤ (1+c)*form H z)
  rw [h.mass] at ht
  unfold amplitude floorProb
  rw [div_pow,le_div_iff₀ (pow_pos h.positive.2 _),← mul_div_assoc,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
