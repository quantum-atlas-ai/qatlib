/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.SpinSymmetry.GroupFourier

set_option warningAsError true

open Qatlib.Concepts.SpinSymmetry

example {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (χ : G →* ℂ) (v : V) :
    characterProjector ρ χ v = v ↔ ∀ h, ρ h v = χ h • v :=
  character_projector_fixed_iff ρ χ v

example {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (χ ψ : G →* ℂ) (h : G) (hne : χ h ≠ ψ h) :
    characterProjector ρ χ * characterProjector ρ ψ = 0 :=
  character_projector_disjoint ρ χ ψ h hne
