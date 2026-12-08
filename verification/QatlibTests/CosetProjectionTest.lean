/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HiddenSubgrp04.MainResults.CosetProjectionTest
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.FiniteGroups.HiddenCosets (Hides)
open Qatlib.Papers.HiddenSubgrp04.MainResults

example (K : Subgroup (Equiv.Perm (Fin 3))) [Fintype K] :
    (cosetTest K)ᴴ = cosetTest K ∧ cosetTest K * cosetTest K = cosetTest K :=
  coset_test_projection K

example {G X : Type} [Group G] [Fintype G] [DecidableEq X]
    (f : G → X) (H K : Subgroup G) [Fintype K] [Fintype ↥(H ⊓ K)]
    (hf : ∀ p q, f p = f q ↔ q * p⁻¹ ∈ H) (m : ℕ) (hn : ¬ K ≤ H) :
    (cosetTensor (cosetTest K) m * cosetTensor (oracleCosetMarginal f) m).trace.re ≤
      (1 / 2 : ℝ)^m :=
  (oracle_coset_test_acceptance f H K hf m).2 hn

example {G X : Type} [Group G] [Fintype G] [DecidableEq X]
    (f : G → X) (H K : Subgroup G) [Fintype K] [Fintype ↥(H ⊓ K)]
    (hf : Hides H f) (m : ℕ) (h : K ≤ H) :
    (cosetTensor (cosetTest K) m * cosetTensor (oracleCosetMarginal fun x => f x⁻¹) m).trace.re =
      1 :=
  (left_coset_oracle_test_acceptance f H K hf m).1 h
