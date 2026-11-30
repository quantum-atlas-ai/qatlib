/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HiddenShift02.MainResults.CosetPhaseReadout

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.HiddenShift02.MainResults.HiddenCosetAlgorithm
open Qatlib.Papers.HiddenShift02.MainResults.CosetPhaseReadout

/-- The whole accepted run has the product probability at the source's negative shift. -/
example {G : Type} [AddCommGroup G] [Fintype G] (g : G → ℂ) (s : G) (r : ℝ)
    (hg : ∀ x, g x ≠ 0 → ‖g x‖ = 1)
    (hf : ∀ ψ, fourier g ψ ≠ 0 → ‖fourier g ψ‖ = r) :
    BornProb (cosetReadout g s) (-s) = supportFraction g * nonzeroCoefficientFraction g :=
  coset_readout_joint_probability g s r hg hf

/-- A zero Fourier coefficient still has a unit-magnitude phase entry. -/
example : ‖inversePhase 0‖ = 1 := norm_inverse_phase 0
