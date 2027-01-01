/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialCurve
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Averages of the two logarithmic responses on the unit interval

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Radial

open Set Filter MeasureTheory
open scoped Topology
variable {P Q R S U V W X Y Z F₁ F₂ G₁ G₂ : Matrix (Fin D) (Fin D) ℂ}
variable {p q w M d c b z ρ τ : ℝ}
variable {f g f₁ f₂ f₃ K K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ}


/-- Integrated tangent response. -/
def rate (W X : Matrix (Fin D) (Fin D) ℂ) := ∫ τ in (0:ℝ)..1, tangent W X τ

/-- Integrated curvature response. -/
def turn (W X Y : Matrix (Fin D) (Fin D) ℂ) := ∫ τ in (0:ℝ)..1, curve W X Y τ

/-- The two inverse factors vary continuously along the chord. -/
theorem continuous_transports (hw : ‖W-1‖ < 1) :
    ContinuousOn (left W) (Icc (0:ℝ) 1) ∧ ContinuousOn (right W) (Icc (0:ℝ) 1) := by
  have hl : ContinuousOn (left W) (Icc (0:ℝ) 1) := fun τ ht =>
    (continuous_left (L:=fun _ : ℝ => W) (p:=id) continuousAt_const continuousAt_id
      hw ht).continuousWithinAt
  exact ⟨hl,continuousOn_const.mul hl⟩

/-- The tangent response is integrable throughout the short-step region. -/
theorem tangent_integrable (hw : ‖W-1‖ < 1) (X : Matrix (Fin D) (Fin D) ℂ) :
    IntervalIntegrable (tangent W X) volume 0 1 := by
  obtain ⟨hl,hr⟩ := continuous_transports hw
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (hl.mul continuousOn_const).mul hr

/-- The second response is integrable with the same interval of validity. -/
theorem curve_integrable (hw : ‖W-1‖ < 1) (X Y : Matrix (Fin D) (Fin D) ℂ) :
    IntervalIntegrable (curve W X Y) volume 0 1 := by
  obtain ⟨hl,hr⟩ := continuous_transports hw
  have ht : ContinuousOn (fun t : ℝ => 2*t) (Icc (0:ℝ) 1) :=
    continuousOn_const.mul continuousOn_id
  have hb : ContinuousOn (bend W X) (Icc (0:ℝ) 1) :=
    (hl.mul ((continuousOn_const.mul hr).mul continuousOn_const)).mul hr
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact ((hl.mul continuousOn_const).mul hr).sub (ht.smul hb)

/-- Transfer a pointwise difference bound to the length-one average. -/
theorem average_sub (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (h : ∀ τ ∈ Icc (0:ℝ) 1, ‖f τ - g τ‖ ≤ b) :
    ‖(∫ τ in (0:ℝ)..1, f τ) - (∫ τ in (0:ℝ)..1, g τ)‖ ≤ b := by
  rw [← intervalIntegral.integral_sub hf hg]
  exact norm_average h

/-- The norm of the first response stays close to the size of the bare derivative. -/
theorem rate_range (hW : W ∈ unitaryGroup _ ℂ) (hw : ‖W-1‖ ≤ 1/4)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    2/3*‖X‖ ≤ ‖rate W X‖ ∧ ‖rate W X‖ ≤ 6/5*‖X‖ := by
  have hh := average_sub (tangent_integrable (by linarith : ‖W-1‖ < 1) X)
    (g:=fun _ => X) intervalIntegrable_const (fun _ ht => tangent_first hW hw ht X)
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at hh
  have hu := norm_average (f:=tangent W X) (fun _ ht => tangent_bound hW hw ht X)
  unfold rate
  constructor
  · rw [norm_sub_rev] at hh
    linarith only [hh,norm_sub_norm_le X (∫ τ in (0:ℝ)..1, tangent W X τ),norm_nonneg X]
  linarith only [hu,norm_nonneg X]

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
