/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AnyCircuit08.MainResults.FourierBlockWitness

/-!
# Fourier block consumer

A caller can extract the dependent auxiliary vector for any representation
row without providing a dispersing lower bound as an input.
-/

set_option warningAsError true

open Qatlib.Papers.AnyCircuit08.MainResults
open Qatlib.Papers.AnyCircuit08.MainResults
open scoped BigOperators

example {G : Type} [Group G] [Fintype G] {Irr : Type} [Fintype Irr]
    (D : GroupFourierData G Irr) (hG : 1 < Fintype.card G)
    (R : ∀ lam, G → Matrix (Fin (D.d lam)) (Fin (D.d lam)) ℂ)
    (hR : ∀ lam g, R lam g ∈ Matrix.unitaryGroup (Fin (D.d lam)) ℂ)
    (hU : ∀ lam i j g, D.U ⟨lam, i, j⟩ g =
      (Real.sqrt ((D.d lam : ℝ) / (Fintype.card G : ℝ)) : ℂ) * R lam g i j)
    (lam : Irr) (i : Fin (D.d lam)) :
    ∃ ψ : Fin (D.d lam) → ℂ, IsUnitVector ψ ∧
      (1 / Real.sqrt 2) * Real.sqrt (Fintype.card G) ≤ ∑ g, ‖∑ j, ψ j * D.U ⟨lam, i, j⟩ g‖ :=
  (fourier_blocks_pseudo_dispersing D hG R hR hU).2.2 lam i

#print axioms fourier_blocks_pseudo_dispersing
