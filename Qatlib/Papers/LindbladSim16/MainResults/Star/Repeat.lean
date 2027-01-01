/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Star.Bound

@[expose] public section

/-!
# Repeated Figure 1 resets converge uniformly on reference inputs

The number of jumps is independent of the Hilbert space dimension.
The constants use the Hamiltonian norm plus the sum of squared jump norms.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Star

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D m : ℕ} {t : ℝ}

open Qatlib.Concepts.RawChannelWord.CptpWordBound

variable (S : Spec D m)


variable {N : ℕ} {ε : ℝ}

/-- One initial ancilla per channel call, with the previous output
environment discarded before beginning the next call. -/
def reset (t : ℝ) (N : ℕ) := run (List.replicate N (channel S (t/N)))

theorem reset_power (t : ℝ) (N : ℕ) :
    (reset S t N).map = (channel S (t/N)).map ^ N :=
  run_replicate _ _

theorem total_system (t : ℝ) (hN : 0 < N) : (N:ℝ)*(t/N) = t := by
  field_simp

private theorem rescale (ht : 0 ≤ t) (hN : 0 < N) :
    (N:ℝ)*(26*root S (t/N) ^ 3) = 26*root S t ^ 3 / Real.sqrt N := by
  rw [root,div_mul_eq_mul_div,Real.sqrt_div (mul_nonneg ht S.size_nonneg),root]
  have hs := Real.sq_sqrt (Nat.cast_nonneg N (α:=ℝ))
  have hp : 0 < Real.sqrt N := by positivity
  field_simp
  nlinarith only [congrArg (fun z : ℝ => z*(t*S.size).sqrt ^ 3) hs]

/-- Full-diamond convergence estimate for every positive step count. -/
theorem error_diamond (ht : 0 ≤ t) (hN : 0 < N) :
    finiteDiamondNorm ((reset S t N).map - S.flow t ht) ≤
      ENNReal.ofReal (26*root S t ^ 3 / Real.sqrt N) := by
  have hu : 0 ≤ t/N := by positivity
  have hx := root_nonneg S (t/N)
  have h := replicate_bound (C:=channel S (t/N)) (E:=S.channel (t/N) hu)
    (by positivity) (single_bound S hu) N
  have he : (S.channel (t/N) hu).map ^ N = S.flow t ht := by
    change S.flow (t/N) hu ^ N = _
    rw [S.flow_power]
    apply LinearMap.ext
    intro X
    change lindbladSemigroup S.model (N*(t/N)) X = lindbladSemigroup S.model t X
    rw [total_system t hN]
  rw [he,rescale S ht hN] at h
  exact h

/-- It suffices to take N at least 676 (t times the size)^3 / ε². -/
theorem sufficient (ht : 0 ≤ t) (hε : 0 < ε) (hN : 0 < N)
    (hb : 676 * (t*S.size)^3 / ε^2 ≤ N) :
    finiteDiamondNorm ((reset S t N).map - S.flow t ht) ≤ ENNReal.ofReal ε := by
  refine (error_diamond S ht hN).trans (ENNReal.ofReal_le_ofReal ?_)
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt N)).mpr
  have hx := root_nonneg S t
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow ε,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,← pow_mul,mul_comm 3, pow_mul,
    root_sq S ht]
  linarith only [(div_le_iff₀ (sq_pos_of_pos hε)).mp hb]

open Filter Topology

/-- Limit asserted in the caption of Figure 1. -/
theorem convergence (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => finiteDiamondNorm ((reset S t N).map - S.flow t ht))
      atTop (𝓝 0) := by
  have hz : Tendsto (fun N : ℕ => 26*root S t ^ 3 / Real.sqrt N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hu := ENNReal.tendsto_ofReal hz
  rw [ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN using error_diamond S ht hN

end Qatlib.Papers.LindbladSim16.MainResults.Star
