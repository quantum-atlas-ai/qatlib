/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Output
public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Projection
public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Timing

@[expose] public section

/-!
# One amplified segment for the actual Lindblad input

The implementation uses the row weights derived from the sequence of
unitaries. The dilation flag and all success-test registers are discarded
at the end of the segment.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.PureStateMath.BornBridge

set_option synthInstance.maxSize 256

/-- The complete channel of one segment of n short steps of duration t. -/
def segment (L : Lists D m q) {t : ℝ} (ht : 0 ≤ t) {n : ℕ}
    (h : (L.rows t).weight ^ n ≤ 4) : QuantumChannel D D :=
  simulated (L.rows t) none (zeroLabel m q) (L.weight_pos ht) h

theorem diamond_triangle (U V W : Module.End ℂ (Operator D)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : finiteDiamondNorm (U-V) ≤ ENNReal.ofReal a)
    (hv : finiteDiamondNorm (V-W) ≤ ENNReal.ofReal b) :
    finiteDiamondNorm (U-W) ≤ ENNReal.ofReal (a+b) := by
  rw [show U-W = (U-V)+(V-W) by abel,ENNReal.ofReal_add ha hb]
  exact (finiteDiamondNorm_algebra D D D _ _ W).1.trans (add_le_add hu hv)

variable (L : Lists D m q)

/-- Explicit diamond bound in Eq. (99) for the physically amplified
channel relative to the repeated successful Kraus map. -/
theorem versus_step {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (h : (L.rows t).weight ^ n ≤ 4)
    {b : ℝ} (he : ‖errorGram (L.spec.kraus t) n‖ ≤ b) :
    finiteDiamondNorm ((segment L ht h).map - L.spec.step t ^ n) ≤
      ENNReal.ofReal ((2+b)*b) := by
  rw [← L.rows_eq t] at he
  have hf := simulated_error (L.rows t) none (zeroLabel m q) (L.weight_pos ht) h he
  rw [L.rows_eq t] at hf
  exact hf

/-- A shared bound for the Euler growth controls the amplified channel
relative to the exact semigroup. -/
theorem versus_flow {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (h : (L.rows t).weight ^ n ≤ 4)
    {b : ℝ} (he : (1+(t*L.spec.size)^2)^n-1 ≤ b) :
    finiteDiamondNorm ((segment L ht h).map -
      L.spec.flow (n*t) (by positivity)) ≤ ENNReal.ofReal ((4+b)*b) := by
  have hg := (L.spec.product_defect ht n).trans he
  have hb := (norm_nonneg _).trans hg
  have hp := (L.spec.power_diamond ht n).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he zero_le_two))
  rw [show (4+b)*b = (2+b)*b + 2*b by ring]
  exact diamond_triangle _ _ _ (by positivity) (by positivity)
    (versus_step L ht h hg) hp

/-- The time-error tradeoff of Eqs. (77) and (99), for every accepted
parameter setting and every positive number of iterations. -/
theorem segment_general {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n)
    (h : (L.rows t).weight ^ n ≤ 4) :
    let C := (3/2)^2 * Real.exp ((3/2)^2)
    finiteDiamondNorm ((segment L ht h).map - L.spec.flow (n*t) (by positivity)) ≤
      ENNReal.ofReal ((4+C)*C/n) := by
  intro C
  have hs := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left L.size_bound ht)
    (Nat.cast_nonneg n)).trans (L.length_bound ht h)
  have hu := geometric_rate hn (mul_nonneg ht L.spec.size_nonneg) hs
  have hc : 0 ≤ C := by unfold C; positivity
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine (versus_flow L ht h hu).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_div_assoc (4+C) C (n:ℝ)]
  exact mul_le_mul_of_nonneg_right (add_le_add_right (div_le_self hc hn') _) (by positivity)

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
