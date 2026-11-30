/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HHLManyBody22.OffGridEnergy

/-! Strict ordinary-module consumer for the off-grid HHL resource and readout. -/

open Qatlib.Papers.HHLManyBody22
open Qatlib.Concepts.HhlAlgorithms.UniformHHL
open Qatlib.Concepts.CoherentSim.CoherentOAA

set_option warningAsError true in
example (d : ℝ) (hd : 0 < d) :
    adjointQueryCount (uniformHHLWord 8 d (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 14 :=
  (offGridEnergyHHL_cost (M := 8) (by decide) d hd (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (Submonoid.one_mem _)).1

set_option warningAsError true in
example (layout : Workspace 8 2 ≃ (Fin 6 → Bool)) (d : ℝ)
    (B W : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    offGridEnergyMagnitude (by decide) 6 layout B W j d 0 = 0 := by
  simp [offGridEnergyMagnitude]
