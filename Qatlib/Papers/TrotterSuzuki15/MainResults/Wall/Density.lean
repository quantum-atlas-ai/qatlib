/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Density of the common punctured domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}


/-- A fixed real-valued cutoff equal to one near the origin. -/
def bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

/-- Remove a small neighborhood of the zero set of the detector. -/
def notch (δ : ℝ) (n : ℕ) (f : Packet) : Packet :=
  multiply (fun x => (bump (n*detector δ x):ℂ))
    (Complex.ofRealCLM.contDiff.comp (bump.contDiff.comp
      (contDiff_const.mul (detector_smooth δ)))) f

/-- Pointwise value of the removed packet. -/
theorem notch_eval (δ : ℝ) (n : ℕ) (f : Packet) (x : ℝ) :
    notch δ n f x = (bump (n*detector δ x):ℂ)*f x := rfl

/-- Each cutoff remainder belongs to the common domain. -/
theorem remainder_mem (δ : ℝ) (n : ℕ) (f : Packet) : f - notch δ n f ∈ domain δ := by
  intro x hx
  have h : Tendsto (fun y => n * detector δ y) (𝓝 x) (𝓝 (0:ℝ)) := by
    have hl := (detector_smooth δ).continuous.continuousAt (x := x)
    simpa only [hx,mul_zero] using hl.tendsto.const_mul (n:ℝ)
  filter_upwards [h.eventually bump.eventuallyEq_one] with y hy
  change bump (n*detector δ y) = 1 at hy
  rw [sub_eval,notch_eval,hy,Complex.ofReal_one,one_mul,sub_self]

/-- The discarded parts converge to zero in the physical norm. -/
theorem notch_small (hd : 0 < δ) (f : Packet) :
    Tendsto (fun n => ‖notch δ n f‖) atTop (𝓝 0) := by
  refine dominated hd f (fun n => notch δ n f) (fun n x => ?_) ?_
  · rw [notch_eval,norm_mul,Complex.norm_real,Real.norm_of_nonneg bump.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) bump.le_one
  intro x hx
  have h := (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr hx)).eventually
    (eventually_ge_atTop bump.rOut)
  filter_upwards [h] with n hn
  have he : bump.rOut ≤ dist (n*detector δ x) 0 := by
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hn
  rw [notch_eval,bump.zero_of_le_dist he,Complex.ofReal_zero,zero_mul]

/-- The common domain is dense in the full packet space. -/
theorem dense (hd : 0 < δ) : DenseRange (domain δ).subtype := by
  intro f
  have hn := tendsto_zero_iff_norm_tendsto_zero.mpr (notch_small hd f)
  have h : Tendsto (fun n => f - notch δ n f) atTop (𝓝 f) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hn
  exact mem_closure_of_tendsto h
    (Eventually.of_forall (fun n => ⟨⟨_,remainder_mem δ n f⟩,rfl⟩))

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
