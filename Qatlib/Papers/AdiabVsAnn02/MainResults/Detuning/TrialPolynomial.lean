/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Kinetic
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Correction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite polynomial for the energy excess of the left-well test
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

open QuantumSpike (average generator)

/-- Weighted finite-size correction of the problem diagonal. -/
def diagonal (p h : ℝ) :=
  A0 p h*W0 p h+A1 p h*W1 p h+A2 p h*W2 p h+28/3*W3 p h

/-- Average the exact diagonal correction in the unnormalized squared trial. -/
theorem diagonal_exact (hn : 0 < n) (p : ℝ) :
    average n p (fun i => tilt n p i^2*residual n p i) = diagonal p (1/n) := by
  rw [diagonal,← weight0 hn,← weight1 hn,← weight2 hn,← weight3 hn]
  simp only [tilted,average,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [residual_eq hn]
  ring

/-- Rescaled excess of the test vector over a target shifted down by 0.03/n. -/
def testValue (s p h : ℝ) :=
  s*diagonal p h+3/100*W0 p h+2*(1-s)*fraction h/spread p*kinetic p h

/-- The finite expression is continuous in inverse size, including at zero. -/
theorem test_continuous (s p : ℝ) : Continuous (testValue s p) := by
  have h0 : Continuous (μ0 p) := by unfold μ0; fun_prop
  have h1 : Continuous (μ1 p) := by unfold μ1; fun_prop
  have h2 : Continuous (μ2 p) := by unfold μ2; fun_prop
  have h3 : Continuous (μ3 p) := by unfold μ3; fun_prop
  have h4 : Continuous (μ4 p) := by unfold μ4; fun_prop
  have h5 : Continuous (μ5 p) := by unfold μ5; fun_prop
  have h6 : Continuous (μ6 p) := by unfold μ6; fun_prop
  have h7 : Continuous (μ7 p) := by unfold μ7; fun_prop
  unfold testValue diagonal W0 W1 W2 W3 A0 A1 A2 fraction kinetic
  fun_prop

/-- Exact limiting polynomial in the variance and its square root. -/
def testLimit (s p : ℝ) :=
  s*curvature p*(4*(p*(1-p))^2+12*(p*(1-p))^3)+
    3/100*(1+2*(p*(1-p))+3*(p*(1-p))^2)+8*(1-s)*spread p*(p*(1-p))

/-- Only even central moments survive in the limiting expression. -/
theorem test_zero (s : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) : testValue s p 0 = testLimit s p := by
  have h0 : μ0 p 0 = 1 := by
    rw [μ0]
  have h1 : μ1 p 0 = 0 := by
    rw [μ1]
  have h2 : μ2 p 0 = p*(1-p) := by
    rw [μ2,h0,h1]
    ring
  have h3 : μ3 p 0 = 0 := by
    rw [μ3,h1,h2]
    ring
  have h4 : μ4 p 0 = 3*(p*(1-p))^2 := by
    rw [μ4,h0,h1,h2,h3]
    ring
  have h5 : μ5 p 0 = 0 := by
    rw [μ5,h1,h2,h3,h4]
    ring
  have h6 : μ6 p 0 = 15*(p*(1-p))^3 := by
    rw [μ6,h0,h1,h2,h3,h4,h5]
    ring
  have h7 : μ7 p 0 = 0 := by
    rw [μ7,h1,h2,h3,h4,h5,h6]
    ring
  unfold testValue diagonal W0 W1 W2 W3 A0 A1 A2 fraction kinetic testLimit
  rw [h0,h1,h2,h3,h4,h5,h6,h7]
  have hr := (spread_pos hp).ne'
  field_simp
  linarith only [congrArg (fun y => 8*(1-s)*(p*(1-p))*y) (spread_sq hp)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
