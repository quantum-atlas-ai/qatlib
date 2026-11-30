/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.PdeDilation.HyperbolicSim
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Concepts.PdeDilation

example {I J : Type} [Fintype I] [Fintype J] (u : I → ℂ) (v : J → ℂ) :
    basisMass (Sum.elim u v) = basisMass u + basisMass v :=
  basis_mass_signal_flux u v

example {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
    (cut : Finset E) (z : E → I ⊕ J → ℂ) (g : E → ℂ)
    (hz : ∀ e ∈ cut, ∀ i, z e (.inl i) = g e * 0) :
    signalReadoutProbability cut z = 0 := by
  rw [signal_readout_probability cut z g (fun _ => 0) hz]
  simp [basisMass]

private def signalFluxState (e : Bool) : Unit ⊕ Unit → ℂ
  | .inl _ => 1
  | .inr _ => if e then 1 else 0

example :
    signalReadoutProbability ({true} : Finset Bool) signalFluxState = 1 / 3 ∧
      (acceptedSignalDensity ({true} : Finset Bool)
        (fun e (i : Unit) => signalFluxState e (.inl i))).trace = 1 := by
  have hfactor : ∀ e ∈ ({true} : Finset Bool), ∀ i : Unit,
      signalFluxState e (.inl i) = (1 : ℂ) * 1 := by
    intros
    simp [signalFluxState]
  constructor
  · rw [signal_readout_probability _ signalFluxState (fun _ => 1) (fun _ => 1) hfactor]
    norm_num [retainedMass, basisMass, Fintype.sum_bool, Fintype.sum_sum_type, signalFluxState]
  · have hnz : retainedMass ({true} : Finset Bool)
        (fun e (i : Unit) => signalFluxState e (.inl i)) ≠ 0 := by
      norm_num [retainedMass, basisMass, signalFluxState]
    have hentry := accepted_signal_density_eq ({true} : Finset Bool)
      (fun e (i : Unit) => signalFluxState e (.inl i)) (fun _ => 1) (fun _ => 1)
      hfactor hnz () ()
    simp [Matrix.trace, hentry, basisMass]
