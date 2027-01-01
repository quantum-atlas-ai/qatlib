/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.GatePowers
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong convergence of the unitary averages on a dense difference range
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


namespace Cayley
variable {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable {u v w : H₁} {G F : Gate H₁}


/-- Cesàro average of powers of a unitary, starting at the
identity. The value at zero is defined for convenience. -/
def average (G : Gate H₁) (n : ℕ) : H₁ →L[ℂ] H₁ :=
  (n:ℝ)⁻¹ • ∑ j ∈ Finset.range n, linear G^j

/-- Action of the average on an individual state. -/
theorem average_apply (G : Gate H₁) (n : ℕ) (u : H₁) :
    average G n u = (n:ℝ)⁻¹ • ∑ j ∈ Finset.range n, (linear G^j) u := by
  rw [average,smul_apply,sum_apply]

/-- Every average contracts the Hilbert norm. -/
theorem average_le (G : Gate H₁) (n : ℕ) (u : H₁) : ‖average G n u‖ ≤ ‖u‖ := by
  rw [average_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  simp only [power_norm,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rcases eq_or_ne n 0 with h|h
  · simp [h]
  rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

/-- The geometric sum telescopes on the difference range. -/
theorem difference_sum (G : Gate H₁) (n : ℕ) (u : H₁) :
    (∑ j ∈ Finset.range n, (linear G^j) (u - G u)) = u - (linear G^n) u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,map_sub,pow_succ,mul_apply_eq_comp,linear_apply]
    abel

/-- The averages converge to zero on the range of I−G. -/
theorem average_difference (G : Gate H₁) (u : H₁) :
    Tendsto (fun n => average G n (u - G u)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * (‖u‖+‖u‖)) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul_const (‖u‖+‖u‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) fun n => ?_
  rw [average_apply,difference_sum,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by rw [power_norm])) (by positivity)

/-- Density of Ran(I−G) is the only hypothesis needed to
extend this strong convergence to all states. -/
theorem average_limit (h : DenseRange (fun u : H₁ => u - G u)) (u : H₁) :
    Tendsto (fun n => average G n u) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨y,hy⟩ := h.exists_dist_lt u (half_pos he)
  filter_upwards [Metric.tendsto_nhds.mp (average_difference G y) (ε/2) (half_pos he)] with n hn
  refine (dist_triangle _ (average G n (y - G y)) _).trans_lt ?_
  have hi : dist (average G n u) (average G n (y - G y)) < ε/2 := by
    rw [dist_eq_norm,← map_sub]
    rw [dist_eq_norm] at hy
    exact (average_le _ _ _).trans_lt hy
  linarith

/-- The difference range for the inverse unitary is equally dense. -/
theorem dense_reverse (h : DenseRange (fun u : H₁ => u - G u)) :
    DenseRange (fun u : H₁ => u - G.symm u) := by
  refine h.mono ?_
  rintro _ ⟨u,rfl⟩
  exact ⟨-G u,by dsimp only; rw [map_neg,LinearIsometryEquiv.symm_apply_apply]; abel⟩

end Cayley

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
