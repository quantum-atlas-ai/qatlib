/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.GroundLine
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.HalfFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common trial direction for both midpoint spectral projections

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}


namespace Tracking

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
variable {T : ℝ}

/-- The same splitting is used in the product and matrix calculations. -/
theorem lower_formula (s : ℝ) : lam0 s = ProductState.base s := by
  rw [lam0,gapFun,ProductState.base,ProductState.splitSize]
  ring_nf

/-- A common upper bound on the energy residual of the midpoint trial. -/
def remainder (n : ℕ) := ((n:ℝ)+1)*(1/Real.sqrt 2)^n

/-- Quantify alignment of the actual lowest eigenline with the known product column. -/
def Aligned (f : Reg n → ℝ) :=
  1 - (Crossing.trialVector n (1/2) ⬝ᵥ ground (field_hermitian f (1/2)))^2 ≤
    (32*remainder n)^2

/-- The trial can have only a small excited component, controlled by the
full-matrix residual and the margin above the trial energy. -/
theorem from_mass (h : n * ProductState.base (1/2) + 1/32 ≤ upper f (1/2))
    (hm : Real.sqrt (Crossing.mass f (1/2)) ≤ remainder n) : Aligned f := by
  have hs : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  rw [← lower_formula] at h
  refine Line.residual (field_hermitian _ _) _ (Crossing.trial_unit n hs) h ?_
  rw [Crossing.mass_eq f hs]
  have h0 := Crossing.mass_nonneg f (1/2)
  have hl := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
  rw [Real.sq_sqrt h0] at hl
  linarith

/-- The reference trial is an exact ground vector. -/
theorem aligned_plain (n : ℕ) [NeZero n] : Aligned (weightPot (n := n)) := by
  apply from_mass
  · rw [← Early.standard]
    have hd : 1/32 ≤ ProductState.splitSize (1/2) := by
      nlinarith [ProductState.split_pos (1/2),ProductState.split_sq (1/2)]
    exact (add_le_add_right hd _).trans (ProductState.next_le n (by norm_num))
  · simp only [Crossing.mass,sub_self,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),
      Finset.sum_const_zero,Real.sqrt_zero]
    unfold remainder
    positivity

/-- At the midpoint the marked eigenline is exponentially close to the same column. -/
theorem aligned_marked (hn : 100 ≤ n) : Aligned (perturbedPot (n := n)) := by
  refine from_mass (Early.second_ge hn ⟨by norm_num,le_rfl⟩) ?_
  have hs : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  rw [Crossing.corner_mass n hs]
  exact mul_le_mul_of_nonneg_left (ground_amplitude_bound hs.1 hs.2 n) (by positivity)

end Tracking

end Qatlib.Papers.AdiabPower02.MainResults.Physical
