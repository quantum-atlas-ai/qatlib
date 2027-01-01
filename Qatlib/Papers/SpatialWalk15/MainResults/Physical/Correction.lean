/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Direction
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Correcting the initial state without changing its overlap with the mark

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


/-- The off-axis part of the target has norm at most one. -/
theorem Prepared.rest_le (h : Prepared H s w z c ε) : ‖rest s w ε‖ ≤ 1 := by
  rw [← h.image]
  nlinarith [h.mass,sq_nonneg ε]

/-- The forcing term is a difference of two vectors in the unit ball. -/
theorem Prepared.adjustment_le (h : Prepared H s w z c ε) :
    ‖adjustment s w z H ε‖ ≤ 2 := by
  unfold adjustment
  apply (norm_sub_le _ _).trans
  rw [scale_norm,h.direction_unit,mul_one,abs_of_pos h.amp_pos]
  linarith [h.rest_le,h.amp_le]

/-- A small change of the initial vector cancels the first-order
components outside the two trial directions. -/
def Corrects (H : Matrix V V ℂ) (s w z y : EuclideanSpace ℂ V) (c ε : ℝ) :=
  ⟪w,y⟫_ℂ = 0 ∧ (calibration H z ε:ℂ) • loss H y = (ε:ℂ) • adjustment s w z H ε ∧
    ‖y‖ ≤ 4*ε/(1-c)

/-- Existence of the correction without divisions by individual spectral weights. -/
theorem Prepared.correct (h : Prepared H s w z c ε) :
    ∃ y, Corrects H s w z y c ε := by
  obtain ⟨hs,hz⟩ := h.adjustment_off
  obtain ⟨p,hp,he⟩ := h.gap.solve hs
  have hw : ⟪w,p⟫_ℂ = 0 := by
    rw [← he,← dual h.gap.hermitian,h.image,rest,inner_sub_left,inner_smul_left,hp,
      mul_zero,sub_zero] at hz
    exact hz
  have ha : 0 < calibration H z ε := by linarith [h.half]
  have hn := sub_pos.mpr h.gap.bounds.2
  have ht : ‖p‖ ≤ 2/(1-c) := by
    rw [le_div_iff₀ hn,mul_comm]
    apply (h.gap.inverse_bound hp).1.trans
    rw [he]
    exact h.adjustment_le
  refine ⟨((ε/calibration H z ε:ℝ):ℂ) • p,?_,?_,?_⟩
  · rw [inner_smul_right,hw,mul_zero]
  · have hx : loss H (((ε/calibration H z ε:ℝ):ℂ) • p) =
        ((ε/calibration H z ε:ℝ):ℂ) • loss H p := by rw [loss,loss,map_smul,smul_sub]
    rw [hx,he,← mul_smul,← Complex.ofReal_mul,mul_div_cancel₀ _ ha.ne']
  have hε := h.small.1
  rw [scale_norm,abs_of_pos (div_pos hε ha)]
  have hc : ε/calibration H z ε ≤ 2*ε := by
    rw [div_le_iff₀ ha]
    nlinarith [h.half]
  exact (mul_le_mul hc ht (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The correction is small on the scale of the initial overlap. -/
theorem Corrects.input (h : Corrects H s w z y c ε) : ‖s-(s+y)‖ ≤ 4*ε/(1-c) := by
  simpa using h.2.2

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
