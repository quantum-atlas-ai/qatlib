/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GlobalConn21.Reductions
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

open Qatlib.Foundations.GraphQuery.GlobalResponses
open Qatlib.Papers.GlobalConn21.Reductions

private noncomputable def twoVertices : WeightedGraph (Fin 2) where
  weight u v := if u = v then 0 else 3
  nonneg u v := by split <;> norm_num
  symm u v := by simp only [eq_comm (a := u) (b := v)]
  loopless v := by simp

example : restrictedMatvec twoVertices {0} 0 = 0 := by
  simp [restrictedMatvec]

example : cross twoVertices (maskedShores {0, 1} {0}) = 3 := by
  have hshore : ({0, 1} : Finset (Fin 2)) \ {0} = {1} := by decide
  change rectangle twoVertices ({0, 1} \ {0}) {0} = 3
  rw [hshore]
  norm_num [rectangle, matvec, twoVertices]

example : OrResponse (Master twoVertices {0}) {0, 1} := by
  rw [or_master_iff_bis]
  have hshore : ({0, 1} : Finset (Fin 2)) \ {0} = {1} := by decide
  change 0 < rectangle twoVertices ({0, 1} \ {0}) {0}
  rw [hshore]
  norm_num [rectangle, matvec, twoVertices]

example : IsCertificate (fun w : Unit → ℝ => 0 ≤ w ()) (fun w => w ())
    (fun _ => 3) [fun _ => 1] := by
  let tree : LinearTree Unit ℝ := .ask (fun _ => 1) (fun a => .stop a)
  exact tree.path_isCertificate _ _ _ (by norm_num) (fun _ _ => by
    simp [tree, LinearTree.run, linearAnswer])
