/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.MultiscalePowerReadout
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseIntegerOctants

@[expose] public section

/-!
# Failure probability for integer-octant phase readout

[Kitaev1995], Lemma 10. Failure of the integer dyadic decoder implies that
at least one empirical Hadamard direction missed its prescribed window.
The same joint record and source power queries can therefore be used.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- With the same sample threshold as the original record law, the
integer decoder misses the source dyadic precision with mass at most `ε`. -/
theorem integer_multiscale_phase_readout_failure_le {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ : QState I) (φ ε : ℝ) (n s : ℕ)
    (hU : U *ᵥ ψ = eigenPhase φ • ψ) (hε : 0 < ε) (hε1 : ε < 1)
    (hs : multiscalePhaseSamples (n + 1) ε ≤ s) :
    eventMass (multiscalePhaseLaw φ (n + 1) s)
        (fun ω => ¬ WrappedPhaseWithin ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ) - 2))
          (integerMultiscalePhaseDecode n s ω : ℝ) φ) ≤ ε := by
  classical
  have hs0 : 0 < s := (multiscale_phase_samples_pos (n+1) (Nat.succ_pos n) ε hε hε1).trans_le hs
  have h := multiscale_empirical_failure_le U ψ φ ε n s hU hε hε1 hs
  unfold eventMass at h ⊢
  apply le_trans _ h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨hw.1, ?_⟩
    by_contra hn
    apply hw.2
    apply integer_multiscale_phase_precision n s hs0 ω φ
    intro j
    by_contra hj
    exact hn ⟨j, hj⟩
  · intro ω _ _
    exact (multiscalePhaseLaw φ (n+1) s).nonneg ω

/-- The actual power-oracle trials with integer-octant processing attain
Lemma 10's precision and failure guarantee with the same query count. -/
theorem lemma10_integer_multiscale_power_readout {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ : QState I) (φ ε : ℝ) (n : ℕ)
    (hψ : Normalized ψ) (hU : U *ᵥ ψ = eigenPhase φ • ψ) (hε : 0 < ε) (hε1 : ε < 1) :
    let s := multiscalePhaseSamples (n+1) ε
    (∑ ω ∈ Finset.univ.filter (fun ω : MultiscalePhaseRecord (n+1) s =>
      ¬ WrappedPhaseWithin ((2 : ℝ)^(-((n+1 : ℕ) : ℤ)-2))
        (integerMultiscalePhaseDecode n s ω : ℝ) φ), multiscalePowerRecordMass U ψ (n+1) s ω) ≤ ε ∧
    (∑ j : Fin (n+1), ∑ k : Fin (s+s), QueryCount (multiscalePowerTrial I (n+1) s j k)) = 2*(n+1)*s ∧
    (∑ j : Fin (n+1), ∑ k : Fin (s+s), GateCount (multiscalePowerTrial I (n+1) s j k)) ≤ 10*(n+1)*s := by
  let s := multiscalePhaseSamples (n+1) ε
  obtain ⟨hq, hg⟩ := multiscale_power_word_counts I (n+1) s
  refine ⟨?_, hq, hg⟩
  have h := integer_multiscale_phase_readout_failure_le U ψ φ ε n s hU hε hε1 le_rfl
  unfold eventMass at h
  simpa only [multiscale_power_record_law U ψ φ _ _ hψ hU] using h

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
