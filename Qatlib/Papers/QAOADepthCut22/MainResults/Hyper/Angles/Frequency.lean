/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Center
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The fourth harmonic of the final mixer in the graph objective

The zero central phase removes the diagonal entry. Every other
summand is a square of a second harmonic by the measured-row formula.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Message Real

namespace Terminal

/-- Constant, cosine and sine components at frequency four. -/
def Harmonic (g : ℝ → ℂ) : Prop :=
  ∃ x y z : ℂ, ∀ θ : ℝ, g θ = x + (Real.cos (4*θ) : ℂ)*y + (Real.sin (4*θ) : ℂ)*z

private theorem scale {g : ℝ → ℂ} (h : Harmonic g) (d : ℂ) :
    Harmonic (fun θ => d * g θ) := by
  obtain ⟨x,y,z,h⟩ := h
  refine ⟨d*x,d*y,d*z,fun θ => ?_⟩
  simp only [h]
  ring

private theorem sum {ι : Type} [Fintype ι] (g : ι → ℝ → ℂ) (h : ∀ i, Harmonic (g i)) :
    Harmonic (fun θ => ∑ i, g i θ) := by
  unfold Harmonic at h
  choose x y z he using h
  refine ⟨∑ i, x i,∑ i, y i,∑ i, z i,?_⟩
  intro θ
  simp only [he,Finset.sum_add_distrib,Finset.mul_sum]

private theorem square (a b : ℂ) :
    Harmonic (fun θ => ((Real.cos (2*θ) : ℂ)*a + (Real.sin (2*θ) : ℂ)*b)^2) := by
  refine ⟨(a^2+b^2)/2,(a^2-b^2)/2,a*b,fun θ => ?_⟩
  rw [show 4*θ = 2*(2*θ) by ring,Real.cos_two_mul,Real.sin_two_mul]
  have h : (Real.sin (2*θ) : ℂ)^2 + (Real.cos (2*θ) : ℂ)^2 = 1 :=
    by exact_mod_cast Real.sin_sq_add_cos_sq (2*θ)
  push_cast at h ⊢
  linear_combination b^2 * h

variable {p : ℕ} (β : Fin p → ℝ) (γ : Fin (p+1) → ℝ)

/-- Exact frequency support of the complex graph readout. -/
theorem graph_harmonic : Harmonic fun θ => nuPInf (append β θ) γ := by
  simp only [← binary_infinite,infiniteValue]
  refine scale (sum (fun j θ => (Gamma γ j : ℂ) *
    correlation 1 (append β θ) γ (p+1) (middle (p+1)) j ^ (1+1)) ?_) _
  intro j
  by_cases hj : j = middle (p+1)
  · exact ⟨0,0,0,by simp [hj,center_angle]⟩
  · refine scale ?_ _
    have hw := square (correlation 1 (append β 0) γ (p+1) (middle (p+1)) j)
      (correlation 1 (append β (π/4)) γ (p+1) (middle (p+1)) j)
    exact (show (fun θ => (correlation 1 (append β θ) γ (p+1) (middle (p+1)) j)^(1+1)) = _
        from funext fun θ => congrArg (fun z : ℂ => z^2) (center 1 β γ (p+1) θ hj)).symm ▸ hw

/-- Exact frequency support after taking the real part. -/
theorem cosine_sine :
    ∃ x y z : ℝ, ∀ θ : ℝ,
      (nuPInf (append β θ) γ).re = x + Real.cos (4*θ)*y + Real.sin (4*θ)*z := by
  obtain ⟨x,y,z,h⟩ := graph_harmonic β γ
  refine ⟨x.re,y.re,z.re,fun θ => ?_⟩
  dsimp only at h
  rw [h]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

end Terminal

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
