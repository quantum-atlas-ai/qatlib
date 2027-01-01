/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalInput
public import Qatlib.Papers.LindbladSim16.MainResults.SparseData.Precision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Precision from sparsity and total scaled time

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.SlotDevice (Input)
open Padding
variable {Ω I J : Type} {D n d m q l b a k h g : ℕ} {t ε S : ℝ}


namespace LocalSimulation

/-- Maximum relative row error against the supplied norm bounds. -/
def relative (d l : ℕ) := 2*(d:ℝ)/2^l

/-- Address-independent fractional precision. -/
def depth (d : ℕ) (τ ε : ℝ) :=
  5+Nat.clog 2 (d+1)+Nat.clog 2 (⌈τ/ε⌉₊+1)

theorem relative_nonneg (d l : ℕ) : 0 ≤ relative d l := by unfold relative; positivity

/-- Capacity includes a guard for zero time and for large tolerances. -/
theorem capacity (d : ℕ) (τ ε : ℝ) :
    32*((d:ℝ)+1)*((⌈τ/ε⌉₊:ℝ)+1) ≤ 2^depth d τ ε := by
  have he : 32*(d+1)*(⌈τ/ε⌉₊+1) ≤ 2^depth d τ ε := by
    rw [depth,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_pow_clog one_lt_two _))
      (Nat.le_pow_clog one_lt_two _)
  exact_mod_cast he

/-- The relative error times the time-to-accuracy ratio stays small. -/
theorem relative_small (d : ℕ) (τ ε : ℝ) :
    16*((⌈τ/ε⌉₊:ℝ)+1)*relative d (depth d τ ε) ≤ 1 := by
  rw [relative,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [capacity d τ ε,Nat.cast_nonneg (α:=ℝ) ⌈τ/ε⌉₊]

theorem small (d : ℕ) (τ ε : ℝ) : relative d (depth d τ ε) ≤ 1 := by
  have h : 1 ≤ 16*((⌈τ/ε⌉₊:ℝ)+1) := by
    linarith only [Nat.cast_nonneg (α:=ℝ) ⌈τ/ε⌉₊]
  exact (le_mul_of_one_le_left (relative_nonneg _ _) h).trans (relative_small d τ ε)

/-- The accumulated channel error from all quantized values uses at most half the budget. -/
theorem allocation (d : ℕ) (τ : ℝ) (he : 0 < ε) :
    τ * (6 * relative d (depth d τ ε)) ≤ ε/2 := by
  have h : τ ≤ ((⌈τ/ε⌉₊:ℝ)+1)*ε := by
    rw [←div_le_iff₀ he]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hr := relative_nonneg d (depth d τ ε)
  have hb := mul_le_mul_of_nonneg_right h hr
  have hs := mul_le_mul_of_nonneg_right (relative_small d τ ε) he.le
  linarith only [hb,hs,he]

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
