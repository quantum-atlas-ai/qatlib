/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Output

@[expose] public section

/-!
# Uniform resource guarantee for every time and positive tolerance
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

variable (L : Lists D m q) (d : Fin D ≃ Reg n) (hp : Native.ProductLists d L)

include hp

/-- A direct compressed construction throughout the intermediate
precision regime. There is no polynomial cap on the time-precision ratio. -/
theorem intermediate (ht : 0 ≤ t) (he : 0 < ε)
    (hl : length (t*L.scale) ε ≤ (4:ℝ)^(n+n+n)) :
    Achieves L d t ht ε ((price n m q:ℝ)*factor (scale (t*L.scale)) (accuracy ε)) := by
  let s := L.scale
  let k := segments s t
  let a := budget (t*s) ε
  obtain ⟨ha,hu,hk⟩ : 0 < k*a ∧ k*a ≤ ε ∧ allowance k (k*a) = a := adjust s t he
  obtain ⟨gs,hl',hq,hg,_,hx⟩ := Detector.simulate L d hp ht ha
  have hw : allowance (segments L.scale t) (k*a) = a := hk
  refine ⟨_,gs,hl',hq,(Nat.cast_le.mpr hg).trans ?_,hx.trans (ENNReal.ofReal_le_ofReal hu)⟩
  rw [hw]
  exact main_bound n m q he hl

/-- At small physical times the time factor is floored at one. A
bounded accuracy regularizes the logarithms. Above the dense-synthesis
threshold one exact nonuniform circuit replaces the compressed program. -/
theorem universal (ht : 0 ≤ t) (he : 0 < ε) :
    Achieves L d t ht ε ((price n m q:ℝ)*factor (scale (t*L.scale)) (accuracy ε)) := by
  by_cases hn : n=0
  · subst n
    have hi : L.spec.flow t ht = 1 := scalar d (L.spec.channel t ht)
    refine achieves (identity d) ?_ ?_
    · rw [Nat.cast_zero]
      exact cost_nonneg _ _ _ _ he
    rw [hi]
    exact zero_error _ he.le
  rcases le_total (length (t*L.scale) ε) ((4:ℝ)^(n+n+n)) with hl | hl
  · exact intermediate L d hp ht he hl
  · exact achieves (Native.flow_dense d (by omega) L.spec ht)
      (exact_dense n m q he hl) (zero_error _ he.le)

end Qatlib.Papers.LindbladSim16.MainResults.Ordinary
