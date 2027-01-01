/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.ComparisonLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two thirteen-query curves of Figure 3(b)

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open scoped Kronecker
namespace Partial
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Signed unmarked amplitude for the partial diffusion in Figure 3(b). -/
def amplitude13 (x : ℝ) :=
  -1+14*x+84*x^2-448*x^3-1120*x^4+4032*x^5+5376*x^6-15360*x^7-11520*x^8+28160*x^9+
    11264*x^10-24576*x^11-4096*x^12+8192*x^13

/-- Expand by pairs of adjacent recurrence values, keeping the calculation exact. -/
theorem amplitude13_eq (x : ℝ) : poly x 14-poly x 13 = amplitude13 x := by
  have h₀ : poly x 0 = 0 := rfl
  have h₁ : poly x 1 = 1 := rfl
  have h2 : poly x 2 = 2*x := by
    rw [show poly x 2 = 2*x*poly x 1-poly x 0 by rfl,h₁,h₀]
    ring
  have h3 : poly x 3 = -1+4*x^2 := by
    rw [show poly x 3 = 2*x*poly x 2-poly x 1 by rfl,h2,h₁]
    ring
  have h4 : poly x 4 = -4*x+8*x^3 := by
    rw [show poly x 4 = 2*x*poly x 3-poly x 2 by rfl,h3,h2]
    ring
  have h5 : poly x 5 = 1-12*x^2+16*x^4 := by
    rw [show poly x 5 = 2*x*poly x 4-poly x 3 by rfl,h4,h3]
    ring
  have h6 : poly x 6 = 6*x-32*x^3+32*x^5 := by
    rw [show poly x 6 = 2*x*poly x 5-poly x 4 by rfl,h5,h4]
    ring
  have h7 : poly x 7 = -1+24*x^2-80*x^4+64*x^6 := by
    rw [show poly x 7 = 2*x*poly x 6-poly x 5 by rfl,h6,h5]
    ring
  have h8 : poly x 8 = -8*x+80*x^3-192*x^5+128*x^7 := by
    rw [show poly x 8 = 2*x*poly x 7-poly x 6 by rfl,h7,h6]
    ring
  have h9 : poly x 9 = 1-40*x^2+240*x^4-448*x^6+256*x^8 := by
    rw [show poly x 9 = 2*x*poly x 8-poly x 7 by rfl,h8,h7]
    ring
  have h10 : poly x 10 = 10*x-160*x^3+672*x^5-1024*x^7+512*x^9 := by
    rw [show poly x 10 = 2*x*poly x 9-poly x 8 by rfl,h9,h8]
    ring
  have h11 : poly x 11 = -1+60*x^2-560*x^4+1792*x^6-2304*x^8+1024*x^10 := by
    rw [show poly x 11 = 2*x*poly x 10-poly x 9 by rfl,h10,h9]
    ring
  have h12 : poly x 12 = -12*x+280*x^3-1792*x^5+4608*x^7-5120*x^9+2048*x^11 := by
    rw [show poly x 12 = 2*x*poly x 11-poly x 10 by rfl,h11,h10]
    ring
  have h13 : poly x 13 = 1-84*x^2+1120*x^4-5376*x^6+11520*x^8-11264*x^10+4096*x^12 := by
    rw [show poly x 13 = 2*x*poly x 12-poly x 11 by rfl,h12,h11]
    ring
  have h14 : poly x 14 = 14*x-448*x^3+4032*x^5-15360*x^7+28160*x^9-24576*x^11+8192*x^13 := by
    rw [show poly x 14 = 2*x*poly x 13-poly x 12 by rfl,h13,h12]
    ring
  rw [h14,h13,amplitude13]
  ring

/-- Failure probability of the thirteen-call comparison algorithm. -/
theorem loss13 (x : ℝ) : loss 13 x = x*(amplitude13 x)^2 := by
  rw [loss,amplitude13_eq]

/-- Depth three in the fixed-point recursion has query count thirteen. -/
theorem phase_calls : queries 3 = 13 := by decide

end Partial

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
