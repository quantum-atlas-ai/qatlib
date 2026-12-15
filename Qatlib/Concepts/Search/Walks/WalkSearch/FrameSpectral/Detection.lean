/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Walks.WalkSearch.FrameSpectral.DetectionDefs
public import Qatlib.Concepts.Search.Walks.WalkSearch.FrameSpectral.WalkSpectralBounds
public import Qatlib.Concepts.Search.Walks.WalkSearch.Spectral.SzegedySpectral
public import Qatlib.Concepts.Search.Walks.WalkSearch.Detection.CorrectedSzegedyDetector
public import Qatlib.Concepts.Search.Walks.WalkSearch.ProjectorCS
public import Qatlib.Concepts.Search.Walks.WalkSearch.TauEmbedding.SzegedyTheorem5InteriorNormQuan
public import Qatlib.Concepts.Search.Walks.WalkSearch.Th4Expander.SzegedyTheorem4ExpanderChainQuan
public import Qatlib.Concepts.Search.Walks.WalkSearch.Th4Expander.SzegedyTheorem4ExpanderGroverQuan
public import Qatlib.Concepts.Search.Walks.WalkSearch.WalkDetector.SzegedyTheorem4WalkOracleQuan
public import Qatlib.Concepts.Search.Walks.WalkSearch.MnrsAmplify.WalkSearchCompilation
public import Qatlib.Concepts.Search.Walks.WalkSearch.MnrsAmplify.Theorem3
public import Qatlib.Concepts.Search.Walks.WalkSearch.MnrsAmplify.Proposition3
public import Qatlib.Concepts.Search.Finding.WalkFind.UniformThree.PhaseReflectionSearch

@[expose] public section

/-!
# Source detection endpoint theorems

This module proves `Clause20Spec`, `Clause21Spec`, and `Clause22Spec`, assembling source
detection, empty marked set obstructions, and spectral endpoint estimates. The bundles connect
corrected Szegedy detection with graph access, phase search accounting, and the interior norm
correspondence. The quantum walk spectral framework is developed in [Szegedy2004].

## Main statements

* `stageB_szegedy_source_detection_clause5`: The source detection and graph access bundle.
* `stageB_szegedy_source_detection_clause6`: Empty marked set obstructions and search
  accounting.
* `stageB_szegedy_source_detection_clause7`: The spectral and detection endpoint bundle.

## References

* [Szegedy, 2004][Szegedy2004]
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.WalkFind.UniformThree
open Qatlib.Concepts.WalkSearch.ProjectorCS
open Qatlib.Concepts.WalkSearch.TauEmbedding
open Qatlib.Concepts.WalkSearch.Detection

namespace Qatlib.Concepts.WalkSearch.FrameSpectral

open Matrix
open Qatlib
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib
open Qatlib
open Qatlib
open Qatlib
open Qatlib.Concepts.WalkSearch.MnrsAmplify
open Qatlib
open Qatlib
open Qatlib.Concepts.WalkSearch.WalkDetector
open Qatlib
open Qatlib.Concepts.WalkSearch.Th4Expander
open Qatlib
open Qatlib.Concepts.WalkSearch.MnrsAmplify
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Establishes `Clause20Spec`, combining graph setup and reachable space laws with expander
results, graph bit access, and corrected source detection. -/
theorem stageB_szegedy_source_detection_clause5 : Clause20Spec := by
  refine ⟨fun I _ _ _ P S hP => ⟨graph_setup P S hP, reachable_span_invariant P hP, reachable_two_plane P hP⟩,
          no_exact_gate_cover,
          szegedyTheorem4ExpanderChain,
          szegedyTheorem4ExpanderGrover,
          szegedyTheorem4WalkOracle,
          graph_bit_access_zero_workspace,
          fun I _ _ _ P S δ ε L j U hδ hδ1 hP hε hεp hL hscale hU hp =>
            corrected_szegedy_actual_random_power_detection I P S δ ε L j U hδ hδ1 hP hε hεp hL hscale hU hp,
          mnrs_search_theorem_three_abstract,
          szegedyTheorem5InteriorNorm⟩

/-- Establishes `Clause21Spec`, combining impossibility of finding an element of an empty marked
set with phase search accounting, amplification, and corrected detection. -/
theorem stageB_szegedy_source_detection_clause6 : Clause21Spec := by
  refine ⟨fun I _ _ _ P Sc Uc Cc bound => not_empty_find P Sc Uc Cc bound,
          fun I _ _ P Sc Uc Cc bound => not_empty_walk_find P Sc Uc Cc bound,
          fun I _ _ P Mq k t => by simp [walkFindSuccessProb, edgeMarkedSet, MeasureProb],
          fun M k t hM => phase_search_fresh_access_ledger M k t hM,
          mnrs_search_theorem_three_abstract,
          szegedyTheorem5InteriorNorm,
          fun I _ _ _ P S δ ε L j U hδ hδ1 hP hε hεp hL hscale hU hp =>
            (corrected_szegedy_actual_random_power_detection I P S δ ε L j U hδ hδ1 hP hε hεp hL hscale hU hp).1⟩

/-- Establishes `Clause22Spec`, assembling the interior norm correspondence, endpoint vanishing,
spectral gap estimates, and detection results. -/
theorem stageB_szegedy_source_detection_clause7 : Clause22Spec := by
  refine ⟨szegedyTheorem5InteriorNorm,
          bipartiteTauEndpointVanishes_proof,
          fun I _ _ _ P S δ hδ hδ1 hP =>
            unmarked_principal_gram_and_gap I P S δ hδ hδ1 hP,
          search_via_quantum_walk_proposition3,
          mnrs_search_theorem_three_abstract,
          fun I _ _ _ P S δ ε L j U hδ hδ1 hP hε hεp hL hscale hU hp =>
            (corrected_szegedy_actual_random_power_detection I P S δ ε L j U hδ hδ1 hP hε hεp hL hscale hU hp).1⟩

end Qatlib.Concepts.WalkSearch.FrameSpectral
