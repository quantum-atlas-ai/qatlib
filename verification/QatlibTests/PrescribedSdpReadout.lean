/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.OrderedSearch06.SdpForm.PrescribedSdpReadout

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedSearch06.SdpForm

/-! A strict consumer checks the terminal traces and the zero-query type. -/

example : genTrace (prescribedFinalGram 3) 0 = genTrace (firstIndexGram 3) 0 :=
  terminal_gram_traces 0

example : genTrace (prescribedFinalGram 3) (-1) = genTrace (firstIndexGram 3) (-1) :=
  terminal_gram_traces (-1)

example : PaperSDP 1 0 ↔ PaperInvariantAlgorithm 1 0 :=
  (invariant_algorithm_iff_paper_sdp 1 0).symm

example {n k : ℕ} [NeZero n] (h : PaperSDP n k) :
    ∃ U, QueryCount (tiInvariantQueryWord n k U) = k ∧
      GateCount (tiInvariantQueryWord n k U) = k := by
  obtain ⟨U, _, hq, hg, _⟩ := prescribed_sdp_exact_query_readout h
  exact ⟨U, hq, hg⟩
