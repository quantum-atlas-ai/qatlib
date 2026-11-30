/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SpinFreeSim13.MainResults.WignerMatrixUnits

set_option warningAsError true
set_option autoImplicit false

open Matrix
open Qatlib.Papers.SpinFreeSim13.CoeffModels
open Qatlib.Papers.SpinFreeSim13.MainResults

variable {G : Type} [Group G] [Fintype G] {V : Type} [AddCommGroup V] [Module ℂ V]
  (D : G →* Matrix (Fin 2) (Fin 2) ℂ)
  [Representation.IsIrreducible (matrixRepresentation D)]
  (hU : ∀ g : G, D g⁻¹ = (D g)ᴴ) (ρ : G →* Module.End ℂ V) (Ψ : V)

example : wignerProj D ρ 0 1 (wignerProj D ρ 1 0 Ψ) = wignerProj D ρ 0 0 Ψ := by
  simpa using wignerProj_mul D hU ρ 0 1 1 0 Ψ

example : wignerProj D ρ 0 1 (wignerProj D ρ 0 1 Ψ) = 0 := by
  rw [wignerProj_mul D hU, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
