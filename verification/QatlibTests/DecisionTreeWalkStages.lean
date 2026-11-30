/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DecisionTrees97.MainResults.WalkStages

set_option warningAsError true

open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs
open Qatlib.Papers.DecisionTrees97.MainResults.WalkStages

example :
    lastRootTime (fun t : ℕ => if t ≤ 1 then false else true) false 3 (by decide) = 1 := by
  decide

example (tree : QueryTree Bool Bool Bool)
    (h0 : (run (fun _ => false) tree).1 = false)
    (h1 : ∀ mark, (run (oneMark mark) tree).1 = true) :
    Fintype.card Bool ≤ (run (fun _ => false) tree).2 :=
  exact_terminal_query_lower tree h0 h1

example (known : Bool → Bool) (tree : QueryTree (Sum Bool Bool) Bool Bool)
    (h0 : (run (Sum.elim known (fun _ => false)) tree).1 = false)
    (h1 : ∀ mark, (run (Sum.elim known (oneMark mark)) tree).1 = true) :
    Fintype.card Bool ≤ (run (Sum.elim known (fun _ => false)) tree).2 :=
  exact_query_lower_with_public_answers known tree h0 h1

example {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (tree : Ω → QueryTree Bool Bool Bool)
    (cut : Ω → ℕ) (hw : ∀ seed, 0 ≤ w seed) {p : ℝ} (hp : p ≤ averageDisagreement w tree) :
    p * (Fintype.card Bool : ℝ) ≤
      ∑ seed, w seed *
        (let trace := queryTrace (fun _ => false) (tree seed)
         ((trace.take (cut seed)).toFinset.card : ℝ) + ((trace.drop (cut seed)).length : ℝ)) :=
  average_disagreement_query_lower w tree cut hw hp
