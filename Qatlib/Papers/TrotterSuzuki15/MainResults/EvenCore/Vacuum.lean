/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Gaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual Schwartz vacuum in the one-mode representation
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}


namespace Population
variable {u v w z : Hilbert 1}
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0


/-- Weighted sup bounds for every polynomial multiple of
the Gaussian. -/
theorem Envelope.bounded {F : ℝ → ℝ} (h : Envelope F) (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, ‖x‖^k*‖F x‖ ≤ C := by
  induction h generalizing k with
  | initial => exact ⟨_,bell_bound k⟩
  | add _ _ ih jh =>
    obtain ⟨C,hC⟩ := ih k
    obtain ⟨K,hK⟩ := jh k
    refine ⟨C+K,fun x => ?_⟩
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add (hC x) (hK x)
  | neg _ ih =>
    obtain ⟨C,hC⟩ := ih k
    exact ⟨C,fun x => by rw [norm_neg]; exact hC x⟩
  | linear _ ih =>
    obtain ⟨C,hC⟩ := ih (k+1)
    exact ⟨C,fun x => by rw [norm_mul,← mul_assoc,← pow_succ]; exact hC x⟩

/-- All ordinary derivatives belong to the same envelope class. -/
theorem bell_iterated (n : ℕ) : Envelope (iteratedDeriv n bell) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using Envelope.initial
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.differentiate.2

/-- The Gaussian is a real Schwartz function to every order. -/
def gaussianSchwartz : SchwartzMap ℝ ℝ where
  toFun := bell
  smooth' := bell_smooth
  decay' k n := by
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (bell_iterated n).bounded k

/-- The same Gaussian in the actual complex one-mode domain,
prior to normalization. -/
def gaussianWave : Wave 1 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ axis.toContinuousLinearEquiv
    (gaussianSchwartz.postcompCLM Complex.ofRealCLM)

/-- Evaluation in the single oscillator coordinate. -/
theorem gaussian_eval (x : Configuration 1) : gaussianWave x = (bell (x 0) : ℂ) := by
  rw [← axis_apply]
  rfl

/-- The Gaussian is nonzero as a vector in the physical norm. -/
theorem gaussian_nonzero : gaussianWave ≠ 0 := by
  intro h
  have he := gaussian_eval 0
  rw [h,Coupled.Schrodinger.zero_eval] at he
  simp [bell] at he

/-- Differentiation along the canonical coordinate gives the
exact annihilation equation on Schwartz space. -/
theorem gaussian_down : down gaussianWave = 0 := by
  have hd : D₁ gaussianWave = -X₁ gaussianWave := by
    apply Wave.ext
    intro x
    have he : (fun t : ℝ => gaussianWave (x+t • unit 0)) =
        fun t => (bell (x 0+t):ℂ) := by
      funext t
      rw [gaussian_eval,← coordinate_eval,map_add,map_smul,coordinate_unit,
        ite_eq_left rfl,smul_eq_mul,mul_one,coordinate_eval]
    have hv := line_derivative 0 gaussianWave x
    rw [he] at hv
    have hl : HasDerivAt (fun t : ℝ => x 0+t) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add (x 0)
    have h := hv.unique (((bell_derivative (x 0+0)).comp 0 hl).ofReal_comp)
    change D₁ gaussianWave x = -(X₁ gaussianWave x)
    rw [h,add_zero,mul_one,Complex.ofReal_neg,Complex.ofReal_mul,position_eval,gaussian_eval]
  rw [down,LinearMap.add_apply,hd,add_neg_cancel]

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
