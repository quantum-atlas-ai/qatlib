/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationPhaseReadout
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PowerRangeTransport

@[expose] public section

/-!
# Exact readout with the original permutation power oracle

[Kitaev1995], Theorem 1. For a permutation on a subset of the source
binary register, the trial word uses the source gate with full range
`[0,2^(2*n)]` and cleans the addressed subspace after each call.
The integer grid and continued fraction scan give the exact rational phase.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open Qatlib.Papers.TruncTaylor14.PrepareSelectBinary
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The dyadic addresses for `2*n-1` levels are available in the full
Theorem 1 oracle range. -/
theorem permutation_phase_source_power_range (n : ℕ) (hn : 0 < n) :
    bisectRange ((2*n-2)+1) ≤ 2^(2*n) := by
  unfold bisectRange
  exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The actual multiscale trial word with the larger source power gate. -/
def fullMultiscalePowerTrial (I : Type) [Fintype I] [DecidableEq I]
    (l r s : ℕ) (h : bisectRange l ≤ r) (j : Fin l) (k : Fin (s+s)) :
    Circuit (FullPowerTrialIndex I r) :=
  let e := powerTrialRangeEmbedding I l r h
  extendWord e e.injective (multiscalePowerTrial I l s j k)

/-- The observed bit-string law for the multiscale trials in the larger
power register. The words act on the zero-extended clean starting state. -/
def fullMultiscalePowerRecordMass {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ : QState I) (l r s : ℕ) (h : bisectRange l ≤ r)
    (ω : MultiscalePhaseRecord l s) : ℝ :=
  ∏ j : Fin l, ∏ k : Fin (s+s),
    ∑ p : Fin (r+1) × I,
      BornProb
        (Run (fullPowerTrialOracle U r) (fullMultiscalePowerTrial I l r s h j k)
          (embedPowerTrialState (powerTrialRangeEmbedding I l r h)
            (cleanExponentState l (TensorState ψ (Ket false))))) (p, ω j k)

/-- The full-range source calls preserve the Born law of the dyadic
experiment. -/
theorem full_multiscale_power_record_mass_eq {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ : QState I) (l r s : ℕ) (h : bisectRange l ≤ r)
    (ω : MultiscalePhaseRecord l s) :
    fullMultiscalePowerRecordMass U ψ l r s h ω =
      multiscalePowerRecordMass U ψ l s ω := by
  unfold fullMultiscalePowerRecordMass multiscalePowerRecordMass
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro k _
  unfold fullMultiscalePowerTrial
  rw [run_full_power_trial_word U l r h, born_prob_embed_power_trial_control]

/-- The exact canonical permutation eigenphase is recovered with failure
probability at most `ε` using the original power gate of Theorem 1. The
displayed number counts calls in the actual words using that gate. -/
theorem permutation_phase_source_power_readout {I : Type} [Fintype I] [DecidableEq I]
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
        permutationPhaseReadoutResult n s ω ≠ some phase),
        fullMultiscalePowerRecordMass (permMatrix p) ψ l r s h ω) ≤ ε ∧
      (∑ j : Fin l, ∑ k : Fin (s+s), QueryCount (fullMultiscalePowerTrial I l r s h j k)) =
        2*l*s := by
  obtain ⟨phase, hp0, hp1, hpB, hφ, hprob, hquery⟩ :=
    permutation_phase_power_readout n hn embed p ψ φ ε hψ heig hε hε1
  refine ⟨phase, hp0, hp1, hpB, hφ, ?_, ?_⟩
  · simpa only [full_multiscale_power_record_mass_eq] using hprob
  · simpa only [fullMultiscalePowerTrial, extendWord_queryCount] using hquery

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
