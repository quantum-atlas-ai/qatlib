/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.InfiniteQSP26.MainResults.HankelSystem
import Mathlib.Tactic.NormNum

/-! Strict consumers of the nonzero one-coefficient Riemann–Hilbert system. -/

set_option warningAsError true

open scoped Matrix
open Qatlib.Papers.InfiniteQSP26.MainResults

namespace QatlibTests.InfiniteQSP26HankelSystem

example : hankelSystem 1 1 1 (fun _ => 2) (Sum.inl 0) (Sum.inr 0) = -2 * Complex.I := by
  rw [hankel_system_blocks]
  norm_num [imaginaryHankel, mul_comm]

example (b : EuclideanSpace ℂ (Fin 1 ⊕ Fin 1)) :
    ∃! x, (hankelSystem 1 1 1 (fun _ => 2)).toEuclideanLin x = b :=
  hankel_system_exists_unique 1 1 1 (fun _ => 2) b

end QatlibTests.InfiniteQSP26HankelSystem
