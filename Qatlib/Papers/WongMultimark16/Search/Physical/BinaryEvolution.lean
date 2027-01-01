/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.BinaryRoots
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact two-class evolution for every physical time

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y u v : EuclideanSpace ℂ V}
variable {a b c d q E t γ δ ε : ℝ} {H : Matrix V V ℂ} {T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
variable {β r ω : ℝ}


/-- Resolving the lower-energy phase. -/
theorem phase_lower (E ω t : ℝ) :
    phase (E-ω) t = phase E t *
      ((Real.cos (ω*t):ℂ) + (Real.sin (ω*t):ℂ)*Complex.I) := by
  have he : (-Complex.I*(t:ℂ))*((E-ω:ℝ):ℂ) =
      (-Complex.I*t)*E + ((ω*t:ℝ):ℂ)*Complex.I := by push_cast; ring
  unfold phase
  rw [he,Complex.exp_add,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

/-- Resolving the upper-energy phase. -/
theorem phase_upper (E ω t : ℝ) :
    phase (E+ω) t = phase E t *
      ((Real.cos (ω*t):ℂ) - (Real.sin (ω*t):ℂ)*Complex.I) := by
  rw [← sub_neg_eq_add,phase_lower,neg_mul,Real.cos_neg,Real.sin_neg,
    Complex.ofReal_neg,neg_mul,sub_eq_add_neg]

/-- Superpose the two exact energy components of the physical initial state. -/
theorem Binary.evolution (h : Binary H F x y E β c) (hb : 0 < β) (hc : 0 < c) (t : ℝ) :
    walk H t x = phase (E+bias β) t •
      ((Real.cos (frequency β c*t):ℂ) • x +
        ((Real.sin (frequency β c*t):ℂ)*Complex.I) • partner β c x y) := by
  obtain ⟨hl,hu⟩ := h.pair hb hc
  have h₁ := eigen hl t
  have h₂ := eigen hu t
  rw [phase_lower,map_add] at h₁
  rw [phase_upper,map_sub] at h₂
  linear_combination (norm := module) (1/2:ℂ) • h₁ + (1/2:ℂ) • h₂

/-- The marked projection of the partner state is collinear with the accepted state. -/
theorem Binary.partner_projection (h : Binary H F x y E β c) :
    op (oracle F) (partner β c x y) =
      ((c * (1+bias β) / frequency β c:ℝ):ℂ) • y := by
  rw [partner,map_smul,map_add,map_smul,map_smul,h.2.2.1,h.2.2.2.1]
  push_cast
  simp only [div_eq_mul_inv]
  module

/-- The real part of the amplitude and its quadrature are separated
by the common phase of the two levels. -/
theorem Binary.output (h : Binary H F x y E β c) (hb : 0 < β) (hc : 0 < c) (t : ℝ) :
    op (oracle F) (walk H t x) = phase (E+bias β) t •
      ((((c*Real.cos (frequency β c*t):ℝ):ℂ) +
        ((c*(1+bias β)/frequency β c*Real.sin (frequency β c*t):ℝ):ℂ)*Complex.I) • y) := by
  rw [h.evolution hb hc,map_smul,map_add,map_smul,map_smul,h.partner_projection,h.2.2.1]
  push_cast
  module

/-- On resonance the positive-frequency direction is just the accepted state. -/
theorem resonant_frequency (hc : 0 < c) : frequency 1 c = c := by
  simp [frequency,bias,Real.sqrt_sq hc.le]

/-- The exact final state at the first peak, including its phase. -/
theorem Binary.transfer (h : Binary H F x y E 1 c) (hc : 0 < c) (ht : c*t = Real.pi/2) :
    walk H t x = (phase E t * Complex.I) • y := by
  have hz : bias 1 = 0 := by norm_num [bias]
  have he : partner 1 c x y = y := by
    rw [partner,resonant_frequency hc,hz,Complex.ofReal_zero,zero_smul,zero_add,
      ← mul_smul,inv_mul_cancel₀ (by exact_mod_cast hc.ne'),one_smul]
  rw [h.evolution one_pos hc,he,hz,add_zero,resonant_frequency hc,ht,
    Real.cos_pi_div_two,Real.sin_pi_div_two,Complex.ofReal_zero,Complex.ofReal_one,
    zero_smul,zero_add,one_mul,mul_smul]

end Qatlib.Papers.WongMultimark16.Search.Physical
