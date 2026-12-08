/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.XXZExact18.MainResults.DickeBlocks

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.XXZExact18.MainResults
open scoped Matrix

namespace QatlibTests.XXZDickeBlocks

/-- A general finite Dicke pair lifts its matrix powers to physical bath kets. -/
theorem physical_powers (N n : ℕ) (hn : n < N) (A B Δ : ℝ) (m : ℕ)
    (v : Fin 2 → ℂ) :
    (homogeneousAction (N := N) A B Δ)^[m] (pairKet N n v) =
      pairKet N n (pairHamiltonian N n A B Δ ^ m *ᵥ v) :=
  homogeneous_pair_iterate N n hn A B Δ m v

/-- Exchange vanishes in the actual Hamiltonian at zero transverse coupling. -/
theorem zero_exchange :
    (pairHamiltonian 1 0 0 0 0) 1 0 = 0 ∧ (ladder 1 0 : ℂ) = 1 :=
  missing_exchange_counterexample

/-- The nonzero reverse exchange lands in the up component. -/
theorem reverse_exchange :
    (pairHamiltonian 1 0 1 0 0 *ᵥ ![0, 1]) 0 = (1 : ℂ) ∧
      (pairHamiltonian 1 0 1 0 0 *ᵥ ![0, 1]) 1 = (0 : ℂ) :=
  wrong_spin_counterexample

end QatlibTests.XXZDickeBlocks
