/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ApproxSpan15.MainResults.ReflectionCircuit
import Mathlib.Algebra.Field.ZMod

set_option warningAsError true

open Qatlib.Papers.ApproxSpan15.MainResults.ReflectionCircuit

namespace QatlibTests.ApproxSpanReflectionCircuit

private def subspaces (_ : ZMod 2) (a : ZMod 2) : Submodule ℂ ℂ :=
  if a = 0 then ⊤ else ⊥

example (v : ZMod 2 → ℂ) :
    run id subspaces reflectionWord (clean v) (0 : ZMod 2) 0 = v 0 := by
  have h := congrFun (congrFun (run_reflection_word id subspaces v) 0) 0
  simpa [clean, subspaces, two_smul, Submodule.starProjection_top] using h

example (v : ZMod 2 → ℂ) :
    run id subspaces reflectionWord (clean v) (1 : ZMod 2) 0 = -v 1 := by
  have h := congrFun (congrFun (run_reflection_word id subspaces v) 1) 0
  simpa [clean, subspaces] using h

example (v : ZMod 2 → ℂ) :
    run id subspaces reflectionWord (clean v) (1 : ZMod 2) 1 = 0 := by
  have h := congrFun (congrFun (run_reflection_word id subspaces v) 1) 1
  simpa [clean, subspaces] using h

example : queryCount reflectionWord = 2 := reflection_word_queries

end QatlibTests.ApproxSpanReflectionCircuit
