/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HiddenTransl02.MainResults.FourRegisterSampling
import Mathlib.Data.ZMod.Basic

set_option warningAsError true

open Qatlib.Papers.HiddenTransl02.MainResults
open Qatlib.Foundations.QueryWordCore.Circuit

example (x : ZMod 2) :
    answerPair id (fun y : ZMod 2 => y - 1) (x + 1) true =
      answerPair id (fun y : ZMod 2 => y - 1) x false :=
  answerPair_translate id (fun y => y - 1) 1 (fun y => add_sub_cancel_right y 1) x

example (e : ZMod 2 ≃ AddChar (ZMod 2) ℂ) :
    QueryCount (samplingWord (S := ZMod 2) e) = 1 ∧
    GateCount (samplingWord (S := ZMod 2) e) = 1 :=
  (sampling_word_resources e 0 id (fun y : ZMod 2 => y - 1)).2.2

example (e : ZMod 2 ≃ AddChar (ZMod 2) ℂ) :
    QueryCount ([Step.query] : Circuit (SamplingReg (ZMod 2) (ZMod 2))) +
      QueryCount (samplingWord (S := ZMod 2) e) = 2 :=
  (sampling_split_resources e 0 id (fun y : ZMod 2 => y - 1)).2.2.1

example (e : ZMod 2 ≃ AddChar (ZMod 2) ℂ) :
    (∑ y : ZMod 2, ∑ a : ZMod 2 × ZMod 2,
      ‖Run (pairedOracle 0 id (fun x : ZMod 2 => x - 1)) (samplingWord e)
        (samplingInit (ZMod 2) 0) ((y,true),a)‖ ^ 2) = 1 / 2 :=
  (informative_sample_cost e 0 id (fun x => x - 1) Function.injective_id 1
    (fun x => add_sub_cancel_right x 1) (by decide)).1
