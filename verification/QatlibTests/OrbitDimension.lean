/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.SymGroupRep.OrbitDimension
import Mathlib.Data.Rat.Defs

set_option warningAsError true

open Qatlib.Foundations.SymGroupRep
open Representation

example {G : Type*} [Monoid G] :
    (1 : ℚ) ∈ (orbitSpan (trivial ℚ G ℚ) 1).toSubmodule :=
  mem_orbitSpan _ _

example {K G V W : Type*} [Field K] [Monoid G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {ρ : Representation K G V} {σ : Representation K G W}
    [IsIrreducible ρ] (f : IntertwiningMap ρ σ) (hf : f ≠ 0) {v : V} (hv : v ≠ 0) :
    Module.finrank K (orbitSpan σ (f v)).toSubmodule = Module.finrank K V :=
  finrank_orbitSpan_image f hf hv
