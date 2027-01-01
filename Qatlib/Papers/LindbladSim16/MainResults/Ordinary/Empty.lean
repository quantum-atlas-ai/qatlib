/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Bound

@[expose] public section

/-!
# Zero-gate implementation on a singleton system or at vacuous precision
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Ordinary

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth grid)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance slots)

variable {D n m q b h k : ℕ}

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Native (Realized factor)

variable {s t τ ε : ℝ}

theorem identity (d : Fin D ≃ Reg n) :
    Realized d 0 (1 : Module.End ℂ (Operator D)) 0 := by
  have hh := Native.realize_power (1 : Gate Bool D) false d Native.digit
    (Native.Compiles.identity _) 0
  simp only [Native.space,pow_zero,zero_mul,zero_add] at hh
  exact hh

theorem scalar (d : Fin D ≃ Reg 0) (T : QuantumChannel D D) :
    T.map = (1 : Module.End ℂ (Operator D)) := by
  let _ : Unique (Fin D) := ⟨⟨d.symm (fun _ => false)⟩,
    fun x => d.injective (Subsingleton.elim _ _)⟩
  apply LinearMap.ext
  intro X
  ext i j
  rw [Subsingleton.elim i default,Subsingleton.elim j default]
  have ht := T.tracePreserving X
  simp only [Matrix.trace,Fintype.sum_unique,Matrix.diag_apply] at ht
  exact ht

theorem zero_error (U : Module.End ℂ (Operator D)) (he : 0 ≤ ε) :
    finiteDiamondNorm (U-U) ≤ ENNReal.ofReal ε := by
  refine (finiteDiamondNorm_le_iff_uniform _ _ _ _ he).mpr ?_
  intro r X
  rw [diamond_tensorLeft_map_sub,sub_self,Matrix.traceNorm_zero]
  exact mul_nonneg he (Matrix.traceNorm_nonneg _)

theorem vacuous (L : Lists D m q) (ht : 0 ≤ t) (he : 2 ≤ ε) :
    finiteDiamondNorm (1-L.spec.flow t ht) ≤ ENNReal.ofReal ε := by
  refine (finiteDiamondNorm_le_iff_uniform _ _ _ _ (zero_le_two.trans he)).mpr ?_
  intro r X
  rw [diamond_tensorLeft_map_sub]
  have hi : tensorLeft (1 : Module.End ℂ (Operator D)) X = X := tensorLeft_id X
  rw [hi]
  refine ((Qatlib.Papers.RepeatedLind23.MainResults.Collision.triangle _ _).trans (add_le_add le_rfl (L.spec.flow_contraction ht X))).trans ?_
  rw [←two_mul]
  exact mul_le_mul_of_nonneg_right he (Matrix.traceNorm_nonneg _)

end Qatlib.Papers.LindbladSim16.MainResults.Ordinary
