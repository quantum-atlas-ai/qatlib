/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Modes
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact amplitudes of the six legal strings

Combine the four eigenphases. The isolated vertex oscillates
at frequency 1. The two endpoints share the probability of
the symmetric excitation at frequency √2.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Independent.OneEdge

open Real Matrix

private def wave (u : ℝ) : ℂ := (cos u : ℂ) - (sin u : ℂ) * Complex.I

private theorem phase (u : ℝ) : Complex.exp ((↑(-u) : ℂ) * Complex.I) = wave u := by
  rw [Complex.exp_ofReal_mul_I,cos_neg,sin_neg,Complex.ofReal_neg,wave]
  ring

private theorem phase_split (b : ℝ) (s t : ℂ) (u v : ℝ) (hu : (u:ℂ) = s) (hv : (v:ℂ) = 2*t) :
    Complex.exp (-Complex.I * (b:ℂ) * (s+2*t)) = wave (u*b) * wave (v*b) := by
  rw [← phase,← phase,← Complex.exp_add]
  congr 1
  push_cast
  rw [hu,hv]
  ring

/-- Product formula for the amplitudes of Eq. (41) in the one-walk case. -/
theorem amplitude (b : Fin 1 → ℝ) (γ : Fin 0 → ℝ) (a : Bool) (j : Option Bool) :
    state graph b γ (label a j) =
      (if a then -Complex.I * (sin (b 0) : ℂ) else (cos (b 0) : ℂ)) *
        (if j.isSome then -Complex.I * (sin (√2 * b 0) : ℂ) * ((√2 / 2 : ℝ) : ℂ)
          else (cos (√2 * b 0) : ℂ)) := by
  let d : ℂ := ((√2 / 2 : ℝ) : ℂ)
  have hd : d^2 = 1/2 := by
    have h : (√2/2 : ℝ)^2 = 1/2 := by rw [div_pow,sq_sqrt (by norm_num)]; norm_num
    unfold d
    rw [← Complex.ofReal_pow,h]
    norm_num
  have hn : (-d)^2 = 1/2 := by rw [neg_sq,hd]
  have h₂ : (↑(√2):ℂ) = 2*d := by unfold d; push_cast; ring
  have h₃ : (↑(-√2):ℂ) = 2*(-d) := by rw [Complex.ofReal_neg,h₂]; ring
  rw [one_walk,decompose d,Matrix.mulVec_smul,Matrix.mulVec_add,
    Matrix.mulVec_add,Matrix.mulVec_add,
    evolve_mode _ 1 d (by norm_num) hd,evolve_mode _ 1 (-d) (by norm_num) hn,
    evolve_mode _ (-1) d (by norm_num) hd,evolve_mode _ (-1) (-d) (by norm_num) hn,
    phase_split _ 1 d 1 _ (by simp) h₂,phase_split _ 1 (-d) 1 _ (by simp) h₃,
    phase_split _ (-1) d (-1) _ (by simp) h₂,phase_split _ (-1) (-d) (-1) _ (by simp) h₃]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,mode_label,neg_mul,one_mul,
    wave,cos_neg,sin_neg,Complex.ofReal_neg]
  unfold d
  split <;> split <;> ring

/-- Born weights for each of the six legal outcomes. -/
theorem probability_label (b : Fin 1 → ℝ) (γ : Fin 0 → ℝ) (a : Bool) (j : Option Bool) :
    probability graph b γ (label a j) =
      (if a then sin (b 0)^2 else cos (b 0)^2) *
        (if j.isSome then sin (√2 * b 0)^2 / 2 else cos (√2 * b 0)^2) := by
  have h : (√2/2 : ℝ)^2 = 1/2 := by rw [div_pow,sq_sqrt (by norm_num)]; norm_num
  rw [probability,amplitude]
  split <;> split <;> simp only [norm_mul,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,h] <;> ring

end Qatlib.Papers.QAOAOrig14.MainResults.Independent.OneEdge
