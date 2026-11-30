/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.GraphSampling.CommonWitness

open Qatlib.Foundations.GraphSampling

example : (commonWitnesses (⊤ : SimpleGraph (Fin 3)) 0 1).card = 1 := by decide

example {V : Type*} [Fintype V] [DecidableEq V] (w : Finset V) (k : ℕ)
    (draw : Fin k → V) (h : ∀ i, draw i ∉ w) (i : Fin k) :
    ((missedWitnessSamplesEquiv w k ⟨draw, h⟩ i).val) = draw i :=
  rfl
