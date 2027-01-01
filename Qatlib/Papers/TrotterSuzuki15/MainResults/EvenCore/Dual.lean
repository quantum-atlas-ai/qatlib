/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.ProbeGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An algebraic description of the annihilator of the shifted range
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory


/-- A functional vanishing on the shifted range must be a
linear combination of the two homogeneous moments. No topology
on the test space is needed for this implication. -/
theorem representation (L : Packet →ₗ[ℂ] ℂ)
    (hz : ∀ f, L (shiftedOperator d f) = 0) :
    ∃ a b : ℂ, ∀ f : Packet, L f = a*first d f + b*second d f := by
  let u := probe 2 + probe (-2)
  let v := probe 2 - probe (-2)
  obtain ⟨hf,hg⟩ := both_nonzero d
  have h₁ : first d u ≠ 0 := by
    unfold u
    rw [map_add,first_reflect,← two_mul]
    exact mul_ne_zero two_ne_zero hf
  have h₂ : second d v ≠ 0 := by
    unfold v
    rw [map_sub,second_reflect,sub_neg_eq_add,← two_mul]
    exact mul_ne_zero two_ne_zero hg
  have h₃ : first d v = 0 := by simp [v,first_reflect]
  have h₄ : second d u = 0 := by simp [u,second_reflect]
  refine ⟨L u/first d u,L v/second d v,fun f => ?_⟩
  let w := f - (first d f/first d u) • u - (second d f/second d v) • v
  have hw : first d w = 0 := by
    simp only [w,map_sub,map_smul,smul_eq_mul,h₃,mul_zero,div_mul_cancel₀ _ h₁,sub_self]
  have hv : second d w = 0 := by
    simp only [w,map_sub,map_smul,smul_eq_mul,h₄,mul_zero,div_mul_cancel₀ _ h₂,sub_self,sub_zero]
  obtain ⟨z,he⟩ := solve hw hv
  have hl : L w = 0 := by rw [← he,hz]
  simp only [w,map_sub,map_smul,smul_eq_mul] at hl
  rw [sub_eq_iff_eq_add.mp (sub_eq_zero.mp hl)]
  ring

/-- For a fixed center, upper bounds on the two reflected
tests apply separately to the two homogeneous contributions. -/
theorem separate {a b : ℂ} {C : ℝ} {L : Packet →ₗ[ℂ] ℂ}
    (he : ∀ f : Packet, L f = a*first d f + b*second d f)
    (h₁ : ‖L (probe x)‖ ≤ C) (h₂ : ‖L (probe (-x))‖ ≤ C) :
    ‖a‖ * ‖first d (probe x)‖ ≤ C ∧ ‖b‖ * ‖second d (probe x)‖ ≤ C := by
  have hp : L (probe x) + L (probe (-x)) = 2 * (a*first d (probe x)) := by
    rw [he,he,first_reflect,second_reflect]
    ring
  have hm : L (probe x) - L (probe (-x)) = 2 * (b*second d (probe x)) := by
    rw [he,he,first_reflect,second_reflect]
    ring
  have h₃ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have h₄ := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  rw [hp,norm_mul,norm_mul,Complex.norm_ofNat] at h₃
  rw [hm,norm_mul,norm_mul,Complex.norm_ofNat] at h₄
  exact ⟨by linarith,by linarith⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
