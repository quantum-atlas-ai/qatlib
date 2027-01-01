/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Translate
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong differentiation of translations on the common domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge
open MeasureTheory
open scoped ContDiff



/-- A quadratic norm remainder implies the strong derivative at zero. -/
theorem quadratic_derivative {F : ℝ → Packet} {Y : Packet} {C r : ℝ} (hc : 0 ≤ C) (hr : 0 < r)
    (hb : ∀ s : ℝ, |s| ≤ r → ‖F s - F 0 - s • Y‖ ≤ C*s^2) :
    HasDerivAt F Y 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < min r (ε/(C+1)) by positivity)]
    with s hs
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,lt_min_iff,lt_div_iff₀ (by positivity)] at hs
  rw [zero_add,Real.norm_eq_abs]
  refine (hb s hs.1.le).trans ?_
  have hm : C*|s| ≤ ε := by linarith [hs.2,abs_nonneg s]
  rw [← sq_abs,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (abs_nonneg s)

/-- Compact support bounds the pointwise magnitude of every
packet, including its iterated derivatives. -/
theorem Packet.bounded (f : Packet) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M,hM⟩ := f.smooth.continuous.bounded_above_of_compact_support f.compact
  exact ⟨max M 0,le_max_right _ _,fun x => (hM x).trans (le_max_left _ _)⟩

/-- Real smooth cutoffs, viewed as complex wave functions. -/
def cutoff (b : ContDiffBump (0:ℝ)) : Packet :=
  packet (fun x => (b x : ℂ)) (Complex.ofRealCLM.contDiff.comp b.contDiff)
    (b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp))

/-- Evaluate a cutoff packet. -/
@[simp] theorem cutoff_eval (b : ContDiffBump (0:ℝ)) (x : ℝ) :
    cutoff b x = (b x : ℂ) := rfl

/-- Small shifts and the derivative of a fixed packet are all
supported inside a common region where another packet is one. -/
theorem common_cutoff (f : Packet) :
    ∃ b : ContDiffBump (0:ℝ), ∀ s : ℝ, |s| ≤ 1 → ∀ x : ℝ,
      cutoff b x = 1 ∨ (f (x+s) = 0 ∧ f x = 0 ∧ diff f x = 0) := by
  have hk : IsCompact (tsupport f ∪ tsupport (diff f)) := f.compact.union (diff f).compact
  obtain ⟨R,hR,he⟩ := hk.isBounded.subset_closedBall_lt 0 0
  let b : ContDiffBump (0:ℝ) := ⟨R+1,R+2,by linarith,by linarith⟩
  refine ⟨b,fun s hs x => ?_⟩
  by_cases hx : dist x 0 ≤ R+1
  · left
    rw [cutoff_eval,b.one_of_mem_closedBall hx,Complex.ofReal_one]
  right
  have h₀ : x ∉ tsupport f ∪ tsupport (diff f) :=
    fun h => hx ((Metric.mem_closedBall.mp (he h)).trans (by linarith))
  have h₁ : x+s ∉ tsupport f := by
    intro h
    have hh := Metric.mem_closedBall.mp (he (Or.inl h))
    have hi : dist x (x+s) ≤ 1 := by
      rw [Real.dist_eq,show x-(x+s) = -s by ring,abs_neg]
      exact hs
    exact hx ((dist_triangle _ (x+s) _).trans (by linarith))
  exact ⟨image_eq_zero_of_notMem_tsupport h₁,
    image_eq_zero_of_notMem_tsupport (fun h => h₀ (Or.inl h)),
    image_eq_zero_of_notMem_tsupport (fun h => h₀ (Or.inr h))⟩

/-- Translation has the spatial derivative as its actual strong
generator in the ambient Hilbert norm. -/
theorem translation_origin (f : Packet) :
    HasDerivAt (fun s => translation s f) (diff f) 0 := by
  obtain ⟨C,hC,hb⟩ := (diff (diff f)).bounded
  obtain ⟨b,hb'⟩ := common_cutoff f
  apply quadratic_derivative (C := C*‖cutoff b‖) (by positivity) (show (0:ℝ) < 1 by norm_num)
  intro s hs
  rw [mul_right_comm]
  refine Packet.dominated (by positivity) fun x => ?_
  simp only [sub_eval,translation_eval,add_zero,real_eval]
  rcases hb' s hs x with he|⟨he,hf,hd⟩
  · rw [he,norm_one,mul_one]
    exact shift_remainder f hC hb x s
  simp only [he,hf,hd,mul_zero,sub_zero,norm_zero]
  positivity

/-- The translation group with unbounded skew generator d/dx. -/
def drift : Flow Packet where
  gen := diff
  act := translation
  zero := by intro f; ext x; simp
  add := by intro s t f; ext x; simp [add_assoc]
  origin := translation_origin

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
