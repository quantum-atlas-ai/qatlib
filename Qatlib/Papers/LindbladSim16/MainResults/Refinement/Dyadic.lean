/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Refinement.Direct

@[expose] public section

/-!
# Dyadic refinement of the grid for uniform binary addresses
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Refinement

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

variable {N : ℕ} {I J K : Type}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Concepts.Execution.WorkspaceCP

open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.Encoding

variable {r : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Addressed
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles pair Realized)

variable {A : Type} {u v : ℕ}


open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (allowance allowance_pos allowance_one iterations iterations_pos iterations_bound short short_error)

variable (L : Lists D m q) {s t ε a : ℝ} {k : ℕ}

/-- The binary address width for one draw from the Euler mesh. -/
def depth (a : ℝ) := Nat.clog 2 (iterations a+1)

/-- Refine the mesh until all bit patterns represent valid positions. -/
def grid (a : ℝ) := 2 ^ depth a

theorem depth_bound (hs : 1 ≤ t*s) (he : 0 < ε) (hu : ε ≤ 1)
    (hx : 1 < Real.log (t*s/ε)) :
    (depth (allowance (segments s t) ε):ℝ) ≤ 11*Real.log (t*s/ε) :=
  grid_bound hs he hu hx

theorem grid_pos (a : ℝ) : 0 < grid a := by unfold grid; positivity

theorem grid_steps (a : ℝ) : iterations a < grid a :=
  Nat.le_pow_clog one_lt_two (iterations a+1)

theorem grid_segment (ht : 0 ≤ t) (ha : 0 < a) (hu : a ≤ 1)
    (hs : grid a * (t*L.scale) ≤ Real.log 2) :
    finiteDiamondNorm ((short L ht hs (a/32)).map -
      L.spec.flow (grid a*t) (by positivity)) ≤ ENNReal.ofReal a := by
  have hi := iterations_pos a
  have h₀ : 5/(grid a:ℝ) ≤ a/2 :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Nat.cast_le.mpr (grid_steps a).le)).trans (iterations_bound ha)
  have hh : 5*(1/(grid a : ℝ)) ≤ a/2 := by simpa only [←mul_div_assoc,mul_one] using h₀
  refine (short_error L ht (grid_pos a) hs (show 0 < a/32 by positivity) ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · linarith only [hh,hu]
  · linarith only [h₀]

/-- The original short simulator at the finer mesh and the same cutoff. -/
def dyadic (ht : 0 ≤ t) (ε : ℝ) : QuantumChannel D D :=
  let k := segments L.scale t
  let a := allowance k ε
  run (List.replicate k (short L (interval_nonneg ht k (grid a))
    (short_interval _ _ (segments_pos _ _) (grid_pos a) (segments_le _ _)) (a/32)))

theorem dyadic_bound (ht : 0 ≤ t) (he : 0 < ε) :
    finiteDiamondNorm ((dyadic L ht ε).map - L.spec.flow t ht) ≤ ENNReal.ofReal ε := by
  let k := segments L.scale t
  let a := allowance k ε
  let u := interval t k (grid a)
  have hk : 0 < k := segments_pos _ _
  have hu : 0 ≤ u := interval_nonneg ht _ _
  have hs := short_interval t L.scale hk (grid_pos a) (segments_le _ _)
  let C := short L hu hs (a/32)
  let E := L.spec.channel (grid a*u) (by positivity)
  have ha : 0 < a := allowance_pos hk he
  have hc : finiteDiamondNorm (C.map - E.map) ≤ ENNReal.ofReal a :=
    grid_segment L hu ha (allowance_one hk he) hs
  have hd := replicate_bound ha.le hc k
  have hp : E.map ^ k = L.spec.flow t ht := by
    change L.spec.flow (grid a*u) (by positivity) ^ k = _
    rw [L.spec.flow_power]
    apply LinearMap.ext
    intro X
    change lindbladSemigroup L.spec.model (k*(grid a*interval t k (grid a))) X =
      lindbladSemigroup L.spec.model t X
    rw [total_time t hk (grid_pos a)]
  rw [hp] at hd
  refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show a = min ε 1 / k by rfl,mul_div_cancel₀ _ (show (k:ℝ) ≠ 0 by positivity)]
  exact min_le_left _ _

end Qatlib.Papers.LindbladSim16.MainResults.Refinement
