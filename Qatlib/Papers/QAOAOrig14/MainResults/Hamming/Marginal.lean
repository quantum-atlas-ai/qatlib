/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Cost
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Uniform
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One-site marginal of the minimizing circuit

Conjugate a single spin by the π/4 mixer, then use the exact
cost-state density. With the source convention exp(−iγC), a
negative phase increment close to −π/2 favors a zero bit.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming

open Matrix Real OneStep
open Qatlib.Papers.AdiabVsAnn02.MainResults (bitToNat)
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOADepthCut22.MainResults.Hyper (spin)

variable {V : Type} [DecidableEq V] [Fintype V]

private theorem read_spin (C : (V → Bool) → ℝ) (γ : ℝ) (i : V) :
    ((∑ x, probability (single (π/4)) (single γ) C x * spin (x i) : ℝ) : ℂ) =
      star (prepared C γ) ⬝ᵥ
        (pull (evolve (π/4) (mixer V)) (bitZ i) *ᵥ prepared C γ) := by
  have he : circuit 1 (single (π/4)) (single γ) C =
      evolve (π/4) (mixer V) * evolve γ (driver C) := by
    rw [circuit,circuit,Matrix.one_mul]
    rfl
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  rw [← expectation_born,heisenberg,he]
  change star (plus V) ⬝ᵥ (pull _ (bitZ i) *ᵥ plus V) = _
  rw [pull_mul]
  conv_lhs =>
    arg 2
    rw [pull,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec,← Matrix.star_mulVec]
  rfl

private theorem phase_spin (C : (V → Bool) → ℝ) (γ : ℝ) (i : V) :
    ((∑ x, probability (single (π/4)) (single γ) C x * spin (x i) : ℝ) : ℂ) =
      avg (fun x => -Complex.I * (spin (x i) : ℂ) * phase C γ x (toggle i x)) := by
  rw [read_spin,dotProduct,avg]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply,spin_action,show 2*(π/4) = π/2 by ring,cos_pi_div_two,sin_pi_div_two,
    Complex.ofReal_zero,Complex.ofReal_one]
  have h := density C γ x (toggle i x)
  calc
    _ = -Complex.I * (spin (x i) : ℂ) *
        (star (prepared C γ x) * prepared C γ (toggle i x)) := by ring
    _ = _ := by rw [h]; ring

/-- For an arbitrary diagonal cost, a single-site spin expectation
at mixer angle π/4 is a uniform average of oriented sine differences. -/
theorem spin_average (C : (V → Bool) → ℝ) (γ : ℝ) (i : V) :
    ∑ x, probability (single (π/4)) (single γ) C x * spin (x i) =
      average (fun x => spin (x i) * sin (γ * (C x - C (toggle i x)))) := by
  have he := congrArg Complex.re (phase_spin C γ i)
  rw [Complex.ofReal_re,real_average] at he
  refine he.trans (congrArg average ?_)
  funext x
  rw [phase,show Complex.I * ↑γ * ↑(C x - C (toggle i x)) =
    ↑(γ * (C x - C (toggle i x))) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im]
  ring

/-- Exact probability of an occupied site for the finite-size
minimizing objective. No asymptotic expansion of the cost is used. -/
theorem occupation {m : ℕ} (γ : ℝ) (i : Fin (m+1)) :
    ∑ x, probability (single (π/4)) (single γ) cost x * (bitToNat (x i) : ℝ) =
      average (fun x => (1 + sin (γ * increment m (others i x)))/2) := by
  have hs := spin_average (cost (n := m+1)) γ i
  have he (x : Fin (m+1) → Bool) :
      spin (x i) * sin (γ * (cost x - cost (toggle i x))) =
        -sin (γ * increment m (others i x)) := by
    rw [flipped]
    cases x i <;> simp [spin]
  simp only [he] at hs
  have hw (b : Bool) : (bitToNat b : ℝ) = (1 - spin b)/2 := by
    cases b <;> norm_num [bitToNat,spin]
  have hu : ∑ x : Fin (m+1) → Bool, ‖plus _ x‖^2 = 1 := by
    simpa [average] using average_one (V := Fin (m+1))
  simp only [hw,average,← mul_div_assoc,mul_sub,mul_add,mul_one,← Finset.sum_div,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,probability_total,hs,hu]
  simp

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming
