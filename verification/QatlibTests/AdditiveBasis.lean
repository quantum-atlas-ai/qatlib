/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.FiniteRings.AdditiveBasis
import Mathlib.Algebra.Module.Submodule.Lattice

open Qatlib.Foundations.FiniteRings

example :
    (leftMulInIdeal (⊤ : Ideal (ZMod 5)) 2 ⟨3, Submodule.mem_top⟩).val = 1 := by
  decide

example {R : Type*} [Ring R] [Finite R] (g : ℕ → R) (k : ℕ)
    (h : ∀ j < k, g j ∉ prefixAdditiveClosure g j) : k ≤ Nat.log 2 (Nat.card R) :=
  prefix_extensions_le_log_card g k h
