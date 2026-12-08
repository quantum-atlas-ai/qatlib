/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationFixedBoolean
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationMeasuredBits

@[expose] public section

/-!
# The fixed classical phase decoder on the source measurement record

[Kitaev1995], Theorem 1. Using the fixed-shape classical postprocessing
preserves the distribution of the exact permutation readout.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open Qatlib.Papers.TruncTaylor14.PrepareSelectBinary
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Runs fixed-shape Boolean recovery on the grid register of the actual
power-oracle measurement record. -/
noncomputable def permutationFixedReadoutResult (n s : ℕ)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) : PhaseScan :=
  permutationPhaseFixedBoolean n (permutationMeasuredBits n s ω)

/-- The original and fixed-shape Boolean circuits output the same rational
on each individual source record. -/
theorem permutation_fixed_readout_result (n s : ℕ) (hn : 0 < n)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) :
    (permutationFixedReadoutResult n s ω).read = (permutationPhaseBooleanResult n s ω).read := by
  obtain ⟨_, hlt, hlen, _⟩ := permutation_measured_bits_spec n s hn ω
  have hw : (permutationMeasuredBits n s ω).length ≤ 2*n+2 := hlen.trans (by omega)
  exact (permutation_phase_fixed_boolean_spec n _ hlt hw).1.trans
    (permutation_phase_boolean_spec n _ hlt hw).1.symm

/-- Fixed-shape Boolean recovery of the measured register retains the
failure probability and exact number of full-range source power calls. -/
theorem permutation_phase_fixed_source_readout {I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0 < n) (embed : I ↪ Reg n) (p : Equiv.Perm I)
    (ψ : QState I) (φ ε : ℝ) (hψ : Normalized ψ)
    (heig : permMatrix p *ᵥ ψ = eigenPhase φ • ψ) (hε : 0 < ε) (hε1 : ε < 1) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    let r := 2^(2*n)
    let h := permutation_phase_source_power_range n hn
    ∃ phase : ℚ, 0 ≤ phase ∧ phase < 1 ∧ phase.den ≤ 2^n ∧
      (∃ k : ℤ, φ = (phase : ℝ) + k) ∧
      (∑ ω ∈ Finset.univ.filter (fun ω : MultiscalePhaseRecord l s =>
        (permutationFixedReadoutResult n s ω).read ≠ some phase),
        fullMultiscalePowerRecordMass (permMatrix p) ψ l r s h ω) ≤ ε ∧
      (∑ j : Fin l, ∑ k : Fin (s+s), QueryCount (fullMultiscalePowerTrial I l r s h j k)) = 2*l*s := by
  simpa only [permutation_fixed_readout_result n _ hn _] using
    permutation_phase_source_boolean_readout n hn embed p ψ φ ε hψ heig hε hε1

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
