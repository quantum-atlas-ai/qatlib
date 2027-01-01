/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Domain
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact normalization and derivative cost of an input packet
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}


/-- Spatial compression before normalization. -/
def pull (hd : 0 < δ) (f : Packet) : Packet :=
  packet (fun x => f (δ⁻¹*x)) (f.smooth.comp (contDiff_const.mul contDiff_id))
    (f.compact.comp_homeomorph (Homeomorph.mulLeft₀ δ⁻¹ (inv_ne_zero hd.ne')))

/-- Evaluation of the compressed packet. -/
theorem pull_apply (hd : 0 < δ) (f : Packet) (x : ℝ) : pull hd f x = f (δ⁻¹*x) := rfl

/-- Exact change of variables in the physical norm. -/
theorem pull_norm (hd : 0 < δ) (f : Packet) :
    ‖pull hd f‖ = Real.sqrt δ * ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt hd.le,square,square]
  simp only [pull_apply]
  simpa only [abs_of_pos hd,smul_eq_mul] using
    Measure.integral_comp_inv_mul_left (fun y => ‖f y‖^2) δ

/-- Spatial compression multiplies the derivative by 1/δ. -/
theorem diff_pull (hd : 0 < δ) (f : Packet) :
    diff (pull hd f) = δ⁻¹ • pull hd (diff f) := by
  apply Packet.ext
  intro x
  have h : HasDerivAt (fun y => δ⁻¹*y) δ⁻¹ x := by
    simpa using (hasDerivAt_id' x).const_mul δ⁻¹
  have he := (f.derivative (δ⁻¹*x)).scomp x h
  change diff (pull hd f) x = δ⁻¹ • diff f (δ⁻¹*x)
  exact ((pull hd f).derivative x).unique he

/-- A norm-preserving compression of a spatial packet. -/
def compress (hd : 0 < δ) (f : Packet) : Packet := (Real.sqrt δ)⁻¹ • pull hd f

/-- Normalized dilation preserves the full packet norm. -/
theorem compress_norm (hd : 0 < δ) (f : Packet) : ‖compress hd f‖ = ‖f‖ := by
  rw [compress,norm_smul,pull_norm,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hd).ne']

/-- Exact derivative norm after the dilation. -/
theorem compress_cost (hd : 0 < δ) (f : Packet) :
    ‖diff (compress hd f)‖ = ‖diff f‖ / δ := by
  have he : diff (compress hd f) = δ⁻¹ • compress hd (diff f) := by
    rw [compress,compress,← Complex.coe_smul,map_smul,diff_pull,smul_comm,Complex.coe_smul]
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity),compress_norm,div_eq_inv_mul]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
