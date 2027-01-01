/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.QubitBias
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.RootGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The real three-dimensional path associated with the actual qubit

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Bloch

open Motion

/-- Three observables in fixed coordinates, including the interference term. -/
structure Curve where
  /-- Expectation of Pauli X. -/
  x : ℝ → ℝ
  /-- Expectation of Pauli Y. -/
  y : ℝ → ℝ
  /-- Expectation of Pauli Z. -/
  z : ℝ → ℝ

/-- The first quadrature of the coherence. -/
def X (v : QState Bool) :=
  2*((v false).re * (v true).re + (v false).im * (v true).im)

/-- The second quadrature of the coherence. -/
def Y (v : QState Bool) :=
  2*((v false).re * (v true).im - (v false).im * (v true).re)

/-- Difference between the two output probabilities. -/
def Z (v : QState Bool) := ‖v false‖^2 - ‖v true‖^2

/-- Register observables of the exact one-bit evolution. -/
def physical (T : ℝ) : Curve :=
  ⟨fun s => X (bit T s), fun s => Y (bit T s), fun s => Z (bit T s)⟩

/-- The full curve is continuous even if the differential equation is used
only in the interior of the evolution interval. -/
def Regular (v : Curve) :=
  ContinuousOn v.x (Icc 0 1) ∧ ContinuousOn v.y (Icc 0 1) ∧ ContinuousOn v.z (Icc 0 1)

/-- Skew-symmetric generator for the linear interpolation. -/
def Flows (v : Curve) (T : ℝ) :=
  Regular v ∧ ∀ s ∈ Ioo (0:ℝ) 1,
    HasDerivAt v.x (T*s*v.y s) s ∧
    HasDerivAt v.y (T*((1-s)*v.z s - s*v.x s)) s ∧
    HasDerivAt v.z (-T*(1-s)*v.y s) s

/-- Normalization becomes the unit-sphere identity. -/
theorem sphere (T : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    (physical T).x s ^ 2 + (physical T).y s ^ 2 + (physical T).z s ^ 2 = 1 := by
  have he := congrArg (fun a : ℝ => a^2) (normalized T hs)
  simp only [physical,X,Y,Z,Complex.sq_norm,Complex.normSq_apply] at he ⊢
  linarith only [he]

/-- Initial point for all durations, including zero. -/
theorem start (T : ℝ) :
    (physical T).x 0 = 1 ∧ (physical T).y 0 = 0 ∧ (physical T).z 0 = 0 := by
  have he : bit T 0 false = bit T 0 true := by
    rw [(solves T).2]
    simp [Plus,hadamard_apply_false]
  have hm := normalized T (left_mem_Icc.mpr zero_le_one)
  simp only [physical,X,Y,Z,he,Complex.sq_norm,Complex.normSq_apply] at hm ⊢
  exact ⟨by linarith,by ring,sub_self _⟩

/-- Continuity follows directly from the time-ordered solution. -/
theorem regular (T : ℝ) : Regular (physical T) := by
  have h := continuousOn_pi.mp (solves T).1.continuous
  have hf := h false
  have ht := h true
  simp only [Regular,physical,X,Y,Z]
  have hf₁ := Complex.continuous_re.comp_continuousOn hf
  have hf₂ := Complex.continuous_im.comp_continuousOn hf
  have ht₁ := Complex.continuous_re.comp_continuousOn ht
  have ht₂ := Complex.continuous_im.comp_continuousOn ht
  exact ⟨((hf₁.mul ht₁).add (hf₂.mul ht₂)).const_mul _,
    ((hf₁.mul ht₂).sub (hf₂.mul ht₁)).const_mul _,
    (hf.norm.pow 2).sub (ht.norm.pow 2)⟩

end Bloch

end Qatlib.Papers.AdiabPower02.MainResults.Physical
