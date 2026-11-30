/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.LocalResampling.QsatModel

open scoped BigOperators Matrix
open Qatlib.Concepts.LocalResampling

example : Fintype.card (QubitBasis 3) = 8 := by
  rw [card_qubitBasis]
  decide

example (P : Matrix (LocalQubitBasis (∅ : Finset (Fin 1)))
    (LocalQubitBasis (∅ : Finset (Fin 1))) ℂ) :
    liftQubitOperator ∅ P (fun _ => false) (fun _ => true) = 0 :=
  liftQubitOperator_apply_of_not_mem ∅ P (i := 0) (by simp) (by decide)

example {q : Fin 2 → QsatLocalProjector 3} (x : QubitBasis 3 → ℂ)
    (h : (∑ i, (q i).globalOperator) *ᵥ x = 0) : (q 1).globalOperator *ᵥ x = 0 :=
  (qsat_sum_mulVec_eq_zero_iff q x).mp h 1
