/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QAdversary11.PartialCompose.PromiseProduct

set_option warningAsError true

open Qatlib.Concepts.GramQueryCore.LowerBoundTools
open Qatlib.Concepts.GramQueryCore.FilteredNorm
open Qatlib.Concepts.GramQueryCore.GammaDuality
open Qatlib.Papers.QAdversary11.PartialCompose.AdversaryIteration
open Qatlib.Papers.QAdversary11.PartialCompose

/-- The promise accepts only the two constant strings. -/
def equalPairPromise : Finset (Fin 2 → Bool) :=
  {(fun _ => false), (fun _ => true)}

/-- The outer promise really excludes a mixed string. -/
theorem mixedInputExcluded : (fun i : Fin 2 => decide (i = 0)) ∉ equalPairPromise := by
  decide +kernel

/-- An ordinary module can invoke the product bound on a genuinely partial promise. -/
theorem equalPairPromiseProduct :
    let inner : Bool → Fin 1 → Fin 2 := fun b _ => sourceBooleanSymbol b
    let f : equalPairPromise → Bool := fun s => s.val 0
    sourceAdversary (sourceAlphabetDelta
      (fun p : Compatible equalPairPromise (id : Bool → Bool) =>
        sourceIndependentInput inner 2 p.val.2)) (fun p => f p.val.1) =
      sourceAdversary (sourceAlphabetDelta (fun s : equalPairPromise => booleanInput s.val)) f *
        sourceAdversary (sourceAlphabetDelta inner) id := by
  exact partial_adversary_composition (fun b _ => sourceBooleanSymbol b) id equalPairPromise
    (fun s => s.val 0)
