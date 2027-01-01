/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.BinaryEvolution
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact probability and the loss due to detuning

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


/-- Resonance contrast, equal to one at β = 1. -/
def contrast (β c : ℝ) := β*c^2/(frequency β c)^2

/-- The observable depends only on the two-class parameters. -/
def binaryProbability (β c t : ℝ) :=
  c^2 + (1-c^2)*contrast β c*(Real.sin (frequency β c*t))^2

/-- Algebraic simplification of the two squared quadratures. -/
theorem quadrature (hb : 0 < β) (hc : 0 < c) (t : ℝ) :
    (c*Real.cos t)^2 + (c*(1+bias β)/frequency β c*Real.sin t)^2 =
    c^2 + (1-c^2)*contrast β c*(Real.sin t)^2 := by
  have hn := (frequency_pos hb hc).ne'
  rw [mul_pow,mul_pow,div_pow,contrast]
  have hs := frequency_sq hb c
  have ht : (1+bias β)^2-(frequency β c)^2 = β*(1-c^2) := by
    rw [hs]
    unfold bias
    ring
  field_simp
  linear_combination frequency β c ^ 2 * Real.cos_sq_add_sin_sq t +
    Real.sin t ^ 2 * ht

/-- Exact total marked probability at arbitrary positive rate and time. -/
theorem Binary.probability (h : Binary H F x y E β c) (hb : 0 < β) (hc : 0 < c) (t : ℝ) :
    chance F (walk H t x) = binaryProbability β c t := by
  rw [chance_eq,h.output hb hc,phase_action,norm_smul,h.2.2.2.2.2,mul_one,
    Complex.sq_norm,Complex.normSq_add_mul_I,binaryProbability,quadrature hb hc]

/-- At the resonant time the normalized output has total success one. -/
theorem Binary.success (h : Binary H F x y E 1 c) (hc : 0 < c) (ht : c*t = Real.pi/2) :
    chance F (walk H t x) = 1 := by
  rw [h.transfer hc ht,chance_phase F y (by rw [norm_mul,phase_norm,Complex.norm_I,one_mul]),
    chance_eq,h.2.2.2.1,h.2.2.2.2.2,one_pow]

/-- The upper envelope is attained at a quarter turn of the relative phase. -/
theorem binary_peak (hb : 0 < β) (hc : 0 < c) :
    binaryProbability β c (Real.pi/2 / frequency β c) = c^2 + (1-c^2)*contrast β c := by
  rw [binaryProbability,mul_div_cancel₀ _ (frequency_pos hb hc).ne',
    Real.sin_pi_div_two,one_pow,mul_one]

end Qatlib.Papers.WongMultimark16.Search.Physical
