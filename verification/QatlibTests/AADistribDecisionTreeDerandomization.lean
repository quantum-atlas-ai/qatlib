/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AADistrib26.MainResults.DecisionTreeDerandomization
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AADistrib26

namespace QatlibTests.AADistribDecisionTreeDerandomization

private def tree : ResponseTree 1 Bool :=
  .query 0 fun b => .query 0 fun c => .leaf (if b && c then 1 else 0)

private def table (seed : Bool) (_ : Fin 1) (bit : Bool) : Bool := seed || bit

private noncomputable def fairSeed : FinDist Bool where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by norm_num

private noncomputable def zeroInput : FinDist (Fin 1 → Bool) where
  prob x := if x = fun _ => false then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by simp

/-- The repeated-query example has simulation error one half and admits a fixed seed
with no larger error at depth at most two. -/
theorem biased_response_table_example :
    ∃ seed, 0 < fairSeed.prob seed ∧ (tree.fixResponses (table seed)).depth ≤ 2 ∧
      zeroInput.expect (fun x => |(tree.fixResponses (table seed)).eval x|) ≤ 1 / 2 := by
  have h := exists_bit_tree_error_le fairSeed zeroInput table tree (fun _ => 0)
  have hd : tree.depth = 2 := by decide
  have hm : zeroInput.expect
      (fun x => fairSeed.expect (fun seed => |tree.eval (fun i => table seed i (x i))|)) =
        1 / 2 := by
    simp [FinDist.expect, zeroInput, ite_mul]
    norm_num [tree, fairSeed, table, ResponseTree.eval]
  simpa only [hd, sub_zero, hm] using h

example {Ω : Type} [Fintype Ω] (seed : FinDist Ω)
    (responses : Ω → Fin 1 → Bool → Bool) :
    ∃ ω, 0 < seed.prob ω ∧ (tree.fixResponses (responses ω)).depth ≤ tree.depth ∧
      zeroInput.expect (fun x => |(tree.fixResponses (responses ω)).eval x - 0|) ≤
        zeroInput.expect (fun x => seed.expect
          (fun s => |tree.eval (fun i => responses s i (x i)) - 0|)) :=
  exists_bit_tree_error_le seed zeroInput responses tree (fun _ => 0)

end QatlibTests.AADistribDecisionTreeDerandomization
