/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuadChar00.MainResults.DummyTraceReadout

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QuadChar00.MainResults

/-! A strict consumer checks an actual one-query branch over a field of order three. -/

example : MeasureProb (Collapse (firstCharacterQuery (1 : ZMod 3)) (characterFlagEvent 0))
    Finset.univ = (4 : ℝ)⁻¹ := by
  rw [(shifted_character_query_readout (1 : ZMod 3)).2.2.1]
  norm_num [ZMod.card]

example : QueryCount ([Step.query] : Circuit (Option (ZMod 3) × CharacterAnswer)) +
    QueryCount (eraseCharacterWord (F := ZMod 3)) = 2 :=
  (shifted_character_query_readout (1 : ZMod 3)).2.1

example : BornProb (ApplyGate (sourceTraceFourier (F := ZMod 3) 3)ᴴ
    (fillZeroFrequency 3 (1 : ZMod 3))) (-(1 : ZMod 3)) = 1 :=
  (exact_shifted_character_algorithm 3 (by decide) (1 : ZMod 3)).2.2.2.2
