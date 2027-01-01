/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.ComparisonWord
public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Younes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Polynomial and trigonometric forms of the comparison curve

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

/-- Failure polynomial of the partial-diffusion word, parametrized by the
unmarked fraction. The invariant yields a subtraction-free formula. -/
def loss (q : ℕ) (x : ℝ) := x*(poly x (q+1)-poly x q)^2

/-- Conserved quadratic form of the scalar recurrence. -/
theorem invariant (x : ℝ) (q : ℕ) :
    poly x (q+1)^2+poly x q^2-2*x*poly x (q+1)*poly x q = 1 := by
  induction q with
  | zero => norm_num [poly]
  | succ q ih =>
    rw [poly]
    linarith only [ih]

/-- Exact unmarked probability for a finite search problem. -/
theorem failure [Nonempty I] (S : Finset I) (q : ℕ) :
    1-success S q = loss q (1-fraction S) := by
  rw [readout,loss]
  linarith only [invariant (1-fraction S) q]

/-- The printed one-query polynomial is realized by the physical word. -/
theorem once [Nonempty I] (S : Finset I) : success S 1 = younesSuccess (fraction S) := by
  rw [readout,younesSuccess]
  simp only [poly]
  ring

/-- Trigonometric solution with the removable singularity left multiplied out. -/
theorem sine (θ : ℝ) (q : ℕ) :
    poly (Real.cos θ) q * Real.sin θ = Real.sin (q*θ) := by
  induction q using Nat.twoStepInduction with
  | zero => simp [poly]
  | one => simp [poly]
  | more q h₀ h₁ =>
    rw [poly,sub_mul,mul_assoc,h₁,h₀]
    push_cast
    have he : Real.sin (((q:ℝ)+2)*θ)+Real.sin (q*θ) =
        2*Real.cos θ*Real.sin (((q:ℝ)+1)*θ) := by
      have h := Real.sin_sub (((q:ℝ)+1)*θ) θ
      rw [show ((q:ℝ)+1)*θ-θ=q*θ by ring] at h
      rw [show ((q:ℝ)+2)*θ=(q+1:ℝ)*θ+θ by ring,Real.sin_add,h]
      ring
    linarith only [he]

/-- Recover the cited angle form when its denominator is nonzero. The polynomial
form covers the zero-angle endpoint as well. -/
theorem angle [Nonempty I] (S : Finset I) (q : ℕ) (θ : ℝ)
    (hc : Real.cos θ = 1-fraction S) (hs : Real.sin θ ≠ 0) :
    success S q = (1-Real.cos θ)*
      ((Real.sin (((q:ℝ)+1)*θ)/Real.sin θ)^2+(Real.sin (q*θ)/Real.sin θ)^2) := by
  have hh (k : ℕ) : poly (1-fraction S) k = Real.sin (k*θ)/Real.sin θ := by
    rw [← hc]
    exact (eq_div_iff hs).mpr (sine θ k)
  rw [readout,hh,hh,Nat.cast_succ,hc,sub_sub_cancel]

end Partial

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
