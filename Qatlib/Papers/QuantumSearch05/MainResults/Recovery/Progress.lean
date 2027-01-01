/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Monotonicity and normalization at every rank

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
open Filter
open scoped Topology
namespace Ray
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U P : Matrix I I ℂ}


/-- Every recursive test is a probability between zero and one. -/
theorem range (hu : U ∈ unitaryGroup I ℂ) (hp : IsOrthogonalProjector P)
    (s : I) (j : ℕ) : weight U P s j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨projectiveBranchMass_nonneg _ _ _,
    projectiveBranchMass_le_one hp
      (normalized_applyGate (iterate_unitary U P s hu hp j) (normalized_ket s))⟩

/-- Exact improvement at every depth, including both degenerate cases. -/
theorem increment (hu : U ∈ unitaryGroup I ℂ) (hp : IsOrthogonalProjector P)
    (s : I) (j : ℕ) :
    weight U P s (j+1) - weight U P s j =
      weight U P s j * (1 - weight U P s j) * (2 - weight U P s j) := by
  have h : 1-weight U P s (j+1) = (1-weight U P s j)^3 :=
    LCUFixedPoint.step_failure s (iterate_unitary U P s hu hp j) hp
  linarith only [h]

/-- No overshoot occurs at any recursion depth. -/
theorem monotone (hu : U ∈ unitaryGroup I ℂ) (hp : IsOrthogonalProjector P)
    (s : I) : Monotone (weight U P s) := by
  refine monotone_nat_of_le_succ fun j => sub_nonneg.mp ?_
  rw [increment hu hp]
  have ⟨hl,hh⟩ := range hu hp s j
  exact mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hh)) (by linarith)

/-- A mixed starting column gives strict improvement at every pair
of different depths, even when the target is a subspace. -/
theorem strict (hu : U ∈ unitaryGroup I ℂ) (hp : IsOrthogonalProjector P)
    (s : I) (hs : 0 < weight U P s 0) (hl : weight U P s 0 < 1) :
    StrictMono (weight U P s) := by
  refine strictMono_nat_of_lt_succ fun j => sub_pos.mp ?_
  rw [increment hu hp]
  have h0 := hs.trans_le (monotone hu hp s (Nat.zero_le j))
  have h1 : 0 < 1 - weight U P s j := by
    have h : 1-weight U P s j = (1-weight U P s 0)^(3^j) := iterate_failure U P s hu hp j
    rw [h]
    exact pow_pos (sub_pos.mpr hl) _
  exact mul_pos (mul_pos h0 h1) (by linarith)

/-- Positive initial mass suffices for convergence in every target rank. -/
theorem hit (hu : U ∈ unitaryGroup I ℂ) (hp : IsOrthogonalProjector P)
    (s : I) (hs : 0 < weight U P s 0) : Tendsto (weight U P s) atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (range hu hp s 0).2) (by linarith only [hs] : 1-weight U P s 0 < 1)
  have ht := (h.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 3))).const_sub 1
  rw [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  change 1-(1-weight U P s 0)^(3^j) = weight U P s j
  have h1 : 1-weight U P s j = (1-weight U P s 0)^(3^j) := iterate_failure U P s hu hp j
  rw [← h1,sub_sub_cancel]

/-- The target multiplier approaches the normalization required by
the original successful branch. -/
theorem radius (hu : U ∈ unitaryGroup I ℂ) (hp : IsOrthogonalProjector P)
    (s : I) (hs : 0 < weight U P s 0) :
    Tendsto (fun j => ‖gain U P s j‖) atTop (𝓝 (Real.sqrt (1/weight U P s 0))) := by
  refine ((hit hu hp s hs).div_const (weight U P s 0)).sqrt.congr'
    (Eventually.of_forall fun j => ?_)
  rw [gain_mass hu hp s j, mul_div_cancel_right₀ _ hs.ne',Real.sqrt_sq (norm_nonneg _)]

end Ray

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
