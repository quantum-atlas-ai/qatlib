/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Defect

@[expose] public section

/-!
# Trotter approximation of a time-dependent linear interpolation

The norm error telescopes over the actual chronological pulse word.
Each new layer transports all earlier differences isometrically.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral Evolution

open NormedSpace

variable (A B : E →L[ℂ] E) (τ : ℝ)

variable (h : ℝ)

/-- The first k layers on a mesh of step h, in chronological order. -/
def pulses : ℕ → (E →L[ℂ] E)
  | 0 => 1
  | k + 1 => split A B τ (k * h) h * pulses k

variable {A B h}

/-- Every prefix of the product is unitary. -/
theorem pulses_unitary (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (h : ℝ) (k : ℕ) : pulses A B τ h k ∈ unitary (E →L[ℂ] E) := by
  induction k with
  | zero => exact (unitary _).one_mem
  | succ k ih => exact mul_mem (split_unitary τ ha hb _ _) ih

/-- The accumulated error on k layers is at most k times the given
single-slice bound as long as the mesh lies in the unit interval. -/
theorem pulse_error (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hh : 0 ≤ h) {L : ℝ} (hd : ∀ s ∈ Icc (0 : ℝ) 1, ‖defect A B τ s h‖ ≤ L)
    (k : ℕ) (hk : k * h ≤ 1) :
    ‖U (line A B) τ (k*h) - pulses A B τ h k‖ ≤ k * L := by
  induction k with
  | zero => simp [pulses,initial (smooth_line A B).continuous]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hk
    have hk₀ : (k : ℝ) * h ∈ Icc (0 : ℝ) 1 := ⟨by positivity,by linarith⟩
    rw [Nat.cast_succ,add_mul,one_mul,pulses,add_mul,one_mul,add_comm _ L]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (split A B τ (k*h) h * U (line A B) τ (k*h)) _).trans
      (add_le_add (hd _ hk₀) ?_)
    rw [← mul_sub,CStarRing.norm_mem_unitary_mul _ (split_unitary τ ha hb _ _)]
    exact ih hk₀.2

/-- The inverse mesh time is the number of layers. -/
theorem mesh_end {p : ℕ} (hp : 0 < p) : (p : ℝ) * (p : ℝ)⁻¹ = 1 :=
  mul_inv_cancel₀ (by positivity)

/-- At every fixed runtime the actual pair product approaches the exact
evolution in operator norm as the number of layers increases. -/
theorem trotter_limit (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) :
    Tendsto (fun p : ℕ => pulses A B τ (p : ℝ)⁻¹ p) atTop
      (𝓝 (U (line A B) τ 1)) := by
  have hi : Tendsto (fun p : ℕ => (p : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := local_defect A B τ (half_pos hε)
  filter_upwards [eventually_gt_atTop 0,hi.eventually (gt_mem_nhds hδ)] with p hp h
  have he := pulse_error τ ha hb (h := (p : ℝ)⁻¹) (by positivity)
    (fun s hs => hd s hs _ ⟨by positivity,h.le⟩) p (mesh_end hp).le
  rw [mesh_end hp,mul_left_comm,mesh_end hp,mul_one] at he
  rw [dist_comm,dist_eq_norm]
  exact he.trans_lt (half_lt_self hε)

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
