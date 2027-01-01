/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.TailScale
public import Qatlib.Papers.AdiabaticFail05.MainResults.IndependentSuccess
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Work done by a linear schedule on one actual bit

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


namespace Motion

/-- The driven qubit as a function of reduced time in the interval [0,1]. -/
def bit (T : ℝ) := IndependentBit.path.propagated T

/-- Single-qubit probability of one in the computational basis. -/
def likelihood (v : QState Bool) := ‖v true‖^2

/-- Energy of the qubit under the driver (I−X)/2. -/
def kinetic (v : QState Bool) := ‖v false - v true‖^2 / 2

/-- Energy under the interpolated single-qubit Hamiltonian. -/
def work (T s : ℝ) :=
  (1-s) * kinetic (bit T s) + s * likelihood (bit T s)

/-- The vector field for the scaled equation. -/
def speed (T s : ℝ) (v : QState Bool) :=
  (-Complex.I) • (IndependentBit.path.scaled T s *ᵥ v)

/-- The difference of the two coordinate velocities. -/
theorem speed_difference (T s : ℝ) (v : QState Bool) :
    speed T s v false - speed T s v true =
      -Complex.I * T * ((1-(s:ℂ))*(v false-v true) - s*v true) := by
  change (-Complex.I) * ((((T:ℂ) • IndependentBit.ham s) *ᵥ v) false) -
    (-Complex.I) * ((((T:ℂ) • IndependentBit.ham s) *ᵥ v) true) = _
  simp [IndependentBit.ham, IndependentBit.fieldBit, IndependentBit.costBit, PauliX,
    permMatrix, Matrix.mulVec, dotProduct]
  ring

/-- The velocity of the one coordinate includes the diagonal cost. -/
theorem speed_true (T s : ℝ) (v : QState Bool) :
    speed T s v true =
      -Complex.I * T * ((1-(s:ℂ))*(v true-v false)/2 + s*v true) := by
  change (-Complex.I) * ((((T:ℂ) • IndependentBit.ham s) *ᵥ v) true) = _
  simp [IndependentBit.ham, IndependentBit.fieldBit, IndependentBit.costBit, PauliX,
    permMatrix, Matrix.mulVec, dotProduct]
  ring

/-- The velocity-dependent part of the energy derivative cancels identically. -/
theorem cancel (T s : ℝ) (v : QState Bool) :
    (1-s) * (2 * inner ℝ (v false - v true)
      (speed T s v false - speed T s v true) / 2) +
    s * (2 * inner ℝ (v true) (speed T s v true)) = 0 := by
  rw [speed_difference, speed_true, real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  simp [RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- No adiabatic approximation is used in this differential identity. -/
theorem solves (T : ℝ) :
    Evolves (IndependentBit.path.scaled T) (bit T) 1 ∧ bit T 0 = Plus := by
  obtain ⟨h,h0⟩ := IndependentBit.path.propagated_solves IndependentBit.ham_continuous T
  exact ⟨h,h0.trans IndependentBit.initial⟩

/-- Derivative of the instantaneous energy is the cost minus the driver energy. -/
theorem derivative (T : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (work T) (likelihood (bit T s) - kinetic (bit T s)) s := by
  have hd : HasDerivAt (bit T) (speed T s (bit T s)) s :=
    (solves T).1.equation s hs
  have h0 := hasDerivAt_pi.mp hd false
  have h1 := hasDerivAt_pi.mp hd true
  have hk := (h0.sub h1).norm_sq.div_const 2
  have hr := (((hasDerivAt_id' s).const_sub (1:ℝ)).mul hk).add
    ((hasDerivAt_id' s).mul h1.norm_sq)
  apply hr.congr_deriv
  unfold kinetic likelihood
  simp only [Pi.sub_apply]
  linear_combination cancel T s (bit T s)

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
