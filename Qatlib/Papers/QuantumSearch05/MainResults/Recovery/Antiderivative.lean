/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Thirteen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A rational primitive for the thirteen-query comparison polynomial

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

/-- Powers 1 through 9 of the thirteen-query failure polynomial. -/
def partLow (x : ℝ) :=
  1*x^1-28*x^2+28*x^3+3248*x^4-3248*x^5-114688*x^6+114688*x^7+1862144*x^8-1862144*x^9

/-- A primitive for the same coefficient block. -/
def areaLow (x : ℝ) :=
  1/2*x^2-28/3*x^3+28/4*x^4+3248/5*x^5-3248/6*x^6-114688/7*x^7+114688/8*x^8+
    1862144/9*x^9-1862144/10*x^10

/-- Derivative identity for powers one through nine. -/
theorem derivativeLow (x : ℝ) :
    HasDerivAt (areaLow) (partLow x) x := by
  have h1 := ((hasDerivAt_id' x).pow 2).const_mul ((1:ℝ)/2)
  have h2 := h1.sub (((hasDerivAt_id' x).pow 3).const_mul ((28:ℝ)/3))
  have h3 := h2.add (((hasDerivAt_id' x).pow 4).const_mul ((28:ℝ)/4))
  have h4 := h3.add (((hasDerivAt_id' x).pow 5).const_mul ((3248:ℝ)/5))
  have h5 := h4.sub (((hasDerivAt_id' x).pow 6).const_mul ((3248:ℝ)/6))
  have h6 := h5.sub (((hasDerivAt_id' x).pow 7).const_mul ((114688:ℝ)/7))
  have h7 := h6.add (((hasDerivAt_id' x).pow 8).const_mul ((114688:ℝ)/8))
  have h8 := h7.add (((hasDerivAt_id' x).pow 9).const_mul ((1862144:ℝ)/9))
  have h9 := h8.sub (((hasDerivAt_id' x).pow 10).const_mul ((1862144:ℝ)/10))
  convert h9 using 1
  · rfl
  unfold partLow
  ring

/-- Powers 10 through 18 of the thirteen-query failure polynomial. -/
def partMiddle (x : ℝ) :=
  -16807936*x^10+16807936*x^11+93175808*x^12-93175808*x^13-335478784*x^14+
    335478784*x^15+807600128*x^16-807600128*x^17-1310457856*x^18

/-- A primitive for the same coefficient block. -/
def areaMiddle (x : ℝ) :=
  -(16807936/11*x^11)+16807936/12*x^12+93175808/13*x^13-93175808/14*x^14-
    335478784/15*x^15+335478784/16*x^16+807600128/17*x^17-807600128/18*x^18-
    1310457856/19*x^19

/-- Derivative identity for powers ten through eighteen. -/
theorem derivativeMiddle (x : ℝ) :
    HasDerivAt (areaMiddle) (partMiddle x) x := by
  have h10 := (((hasDerivAt_id' x).pow 11).const_mul ((16807936:ℝ)/11)).neg
  have h11 := h10.add (((hasDerivAt_id' x).pow 12).const_mul ((16807936:ℝ)/12))
  have h12 := h11.add (((hasDerivAt_id' x).pow 13).const_mul ((93175808:ℝ)/13))
  have h13 := h12.sub (((hasDerivAt_id' x).pow 14).const_mul ((93175808:ℝ)/14))
  have h14 := h13.sub (((hasDerivAt_id' x).pow 15).const_mul ((335478784:ℝ)/15))
  have h15 := h14.add (((hasDerivAt_id' x).pow 16).const_mul ((335478784:ℝ)/16))
  have h16 := h15.add (((hasDerivAt_id' x).pow 17).const_mul ((807600128:ℝ)/17))
  have h17 := h16.sub (((hasDerivAt_id' x).pow 18).const_mul ((807600128:ℝ)/18))
  have h18 := h17.sub (((hasDerivAt_id' x).pow 19).const_mul ((1310457856:ℝ)/19))
  convert h18 using 1
  · rfl
  unfold partMiddle
  ring

/-- Powers 19 through 27 of the thirteen-query failure polynomial. -/
def partHigh (x : ℝ) :=
  1310457856*x^19+1414529024*x^20-1414529024*x^21-973078528*x^22+973078528*x^23+
    385875968*x^24-385875968*x^25-67108864*x^26+67108864*x^27

/-- A primitive for the same coefficient block. -/
def areaHigh (x : ℝ) :=
  1310457856/20*x^20+1414529024/21*x^21-1414529024/22*x^22-973078528/23*x^23+
    973078528/24*x^24+385875968/25*x^25-385875968/26*x^26-67108864/27*x^27+
    67108864/28*x^28

/-- Derivative identity for powers nineteen through twenty-seven. -/
theorem derivativeHigh (x : ℝ) :
    HasDerivAt (areaHigh) (partHigh x) x := by
  have h19 := ((hasDerivAt_id' x).pow 20).const_mul ((1310457856:ℝ)/20)
  have h20 := h19.add (((hasDerivAt_id' x).pow 21).const_mul ((1414529024:ℝ)/21))
  have h21 := h20.sub (((hasDerivAt_id' x).pow 22).const_mul ((1414529024:ℝ)/22))
  have h22 := h21.sub (((hasDerivAt_id' x).pow 23).const_mul ((973078528:ℝ)/23))
  have h23 := h22.add (((hasDerivAt_id' x).pow 24).const_mul ((973078528:ℝ)/24))
  have h24 := h23.add (((hasDerivAt_id' x).pow 25).const_mul ((385875968:ℝ)/25))
  have h25 := h24.sub (((hasDerivAt_id' x).pow 26).const_mul ((385875968:ℝ)/26))
  have h26 := h25.sub (((hasDerivAt_id' x).pow 27).const_mul ((67108864:ℝ)/27))
  have h27 := h26.add (((hasDerivAt_id' x).pow 28).const_mul ((67108864:ℝ)/28))
  convert h27 using 1
  · rfl
  unfold partHigh
  ring

end Partial

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
