/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QTriangle03.WalkAlgorithms.PatternCopyReadout

set_option warningAsError true

open Qatlib.Concepts.WalkSearch.WalkAlgorithms
open Qatlib.Papers.QTriangle03.WalkAlgorithms

/-- The complete four-vertex pattern. -/
private def clique : OGraph 4 where
  edges := Finset.univ.filter (fun p => p.1 ≠ p.2)
  symm := by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun _ _ h => Ne.symm h
  loopless := by simp

/-- The three known vertices of the clique candidate. -/
private def candidate : Fin (4 - 1) → Fin 4 := Fin.succ

example : (candidateAddresses candidate).length = 37 := by
  rw [candidate_addresses_length]
  decide

example :
    (decodeCandidate clique 0 candidate (candidateTable (adjB clique) candidate)).isSome = true := by
  decide +kernel

example :
    (decodeCandidate clique 0 candidate (candidateTable (fun _ _ => false) candidate)).isNone =
      true := by
  decide +kernel
