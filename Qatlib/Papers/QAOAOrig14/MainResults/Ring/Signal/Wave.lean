/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Operator.Norms.PhaseGeometry.Phase
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real angles for arbitrary unit phases

The cost phase uses γ and the on-site phase uses −2β. Both
parameterizations cover the unit circle on the source angle box.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

open Real
open Qatlib.Concepts.PhaseGeometry.Phase (IsPhase)

/-- The scalar exp(it). -/
def wave (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)

/-- Real-angle expression for the phase. -/
theorem wave_trig (t : ℝ) :
    wave t = (cos t : ℂ) + (sin t : ℂ) * Complex.I := Complex.exp_ofReal_mul_I _

/-- Phases multiply by adding their arguments. -/
theorem wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  rw [wave,wave,wave,Complex.ofReal_add,add_mul,Complex.exp_add]

/-- A whole revolution has scalar one. -/
theorem wave_turn : wave (2*π) = 1 := by simp [wave_trig]

/-- Reversing the argument takes the complex conjugate. -/
theorem wave_neg (t : ℝ) : wave (-t) = star (wave t) := by
  simp only [wave_trig,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,Complex.star_def,
    map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul,mul_neg]

/-- No phase vanishes. -/
theorem wave_ne (t : ℝ) : wave t ≠ 0 := Complex.exp_ne_zero _

/-- Multiplication by an integer number of phases. -/
theorem wave_pow (t : ℝ) (k : ℕ) : wave t ^ k = wave (k*t) := by
  induction k with
  | zero => simp [wave]
  | succ k ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,wave_add]

/-- Every unit phase has an angle in the source cost interval. -/
theorem cost_angle {z : ℂ} (hz : IsPhase z) :
    ∃ t ∈ Set.Icc (0:ℝ) (2*π), wave t = z := by
  have h1 : ‖z‖ = 1 := by
    have he := congrArg norm hz
    simp only [norm_mul,norm_star,norm_one] at he
    nlinarith [norm_nonneg z]
  have h : wave (Complex.arg z) = z := by
    simpa only [wave,h1,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z
  have hl := Complex.neg_pi_lt_arg z
  have hr := Complex.arg_le_pi z
  by_cases hp : 0 ≤ Complex.arg z
  · exact ⟨_,⟨hp,by linarith⟩,h⟩
  · exact ⟨Complex.arg z+2*π,⟨by linarith,by linarith⟩,by rw [wave_add,h,wave_turn,mul_one]⟩

/-- Every unit phase also has an angle in the source mixer interval. -/
theorem mixer_angle {z : ℂ} (hz : IsPhase z) :
    ∃ t ∈ Set.Icc (0:ℝ) π, wave (-(2*t)) = z := by
  obtain ⟨t,⟨hl,hr⟩,ht⟩ := cost_angle hz
  refine ⟨π-t/2,⟨by linarith,by linarith⟩,?_⟩
  rw [show -(2*(π-t/2)) = t + -(2*π) by ring,wave_add,ht,wave_neg,wave_turn,star_one,mul_one]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
