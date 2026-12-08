/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhasePhysicalRecordReadout

@[expose] public section

/-!
# Source resource bound for exact permutation phase readout

[Kitaev1995], Theorem 1. The measured power-access trials supply the
record of one fixed Q postprocessor. The success event is the result
of that word, and the resource totals include both parts of the
experiment, the preparation of the postprocessor's constant wires,
and the rational output copy.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The part of the ordinary Q bound that is independent of the
number of repetitions at each scale. -/
def phaseSourceFixedGateBound (n : ℕ) : ℕ :=
  72*(2*n-2)+6*phaseFixedDecoderWorkBound n+13+2*phaseRationalWordWidth n

/-- On the full-range source power oracle, the observed record and
its physical Q decoder give the exact canonical permutation phase
with failure at most epsilon. The displayed resource totals include
the complete decoder, with no additional calls to the power gate. -/
theorem permutation_phase_physical_source_readout {I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0 < n) (embed : I ↪ Reg n) (p : Equiv.Perm I)
    (ψ : QState I) (φ ε : ℝ) (hψ : Normalized ψ)
    (heig : permMatrix p *ᵥ ψ = eigenPhase φ • ψ) (hε : 0 < ε) (hε1 : ε < 1) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    let r := 2^(2*n)
    let h := permutation_phase_source_power_range n hn
    let c := phaseSourcePostprocessorCircuit n s
    ∃ phase : ℚ, 0 ≤ phase ∧ phase < 1 ∧ phase.den ≤ 2^n ∧
      (∃ k : ℤ, φ = (phase : ℝ)+k) ∧
      (∑ ω ∈ Finset.univ.filter (fun ω : MultiscalePhaseRecord l s =>
        phaseSourcePhysicalResult n s ω ≠ some phase),
        fullMultiscalePowerRecordMass (permMatrix p) ψ l r s h ω) ≤ ε ∧
      IsUnitaryCircuit c ∧
      (∑ j : Fin l, ∑ k : Fin (s+s), QueryCount (fullMultiscalePowerTrial I l r s h j k))+
        QueryCount c = 2*l*s ∧
      (∑ j : Fin l, ∑ k : Fin (s+s), GateCount (fullMultiscalePowerTrial I l r s h j k))+
        GateCount c ≤ 5128*l*s+phaseSourceFixedGateBound n := by
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  let r := 2^(2*n)
  let h := permutation_phase_source_power_range n hn
  let c := phaseSourcePostprocessorCircuit n s
  have hl : 0 < l := by dsimp only [l]; omega
  have hs : 0 < s := multiscale_phase_samples_pos l hl ε hε hε1
  obtain ⟨a, ha, ha', haD, hφ, hprob, hquery, htrials⟩ :=
    permutation_phase_integer_source_readout n hn embed p ψ φ ε hψ heig hε hε1
  let ω₀ : MultiscalePhaseRecord l s := fun _ _ => false
  obtain ⟨hu, hq, _, hpost⟩ := phase_source_postprocessor_resources n s ω₀ hn hs
  change QueryCount c = 0 at hq
  change GateCount c ≤ 5118*s*l+72*(2*n-2)+6*phaseFixedDecoderWorkBound n+
    13+2*phaseRationalWordWidth n at hpost
  refine ⟨a, ha, ha', haD, hφ, ?_, hu, ?_, ?_⟩
  · change (∑ ω ∈ Finset.univ.filter (fun ω : MultiscalePhaseRecord l s =>
      phaseSourcePhysicalResult n s ω ≠ some a),
      fullMultiscalePowerRecordMass (permMatrix p) ψ l r s h ω) ≤ ε
    have hfilter : Finset.univ.filter (fun ω : MultiscalePhaseRecord l s =>
        phaseSourcePhysicalResult n s ω ≠ some a) =
        Finset.univ.filter (fun ω : MultiscalePhaseRecord l s =>
          (phaseIntegerPermutationResult n s ω).read ≠ some a) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        phase_source_physical_result_eq n s ω hn hs]
    rw [hfilter]
    exact hprob
  · rw [hquery, hq, add_zero]
  · calc
      _ ≤ 10*l*s+(5118*s*l+72*(2*n-2)+6*phaseFixedDecoderWorkBound n+13+2*phaseRationalWordWidth n) :=
        Nat.add_le_add htrials hpost
      _ = 5128*l*s+phaseSourceFixedGateBound n := by
        unfold phaseSourceFixedGateBound
        ring

/-- The sample bound applied to the actual full readout resources gives
a logarithmic trial term and the explicit polynomial ordinary gate term. -/
theorem phase_source_readout_log_bounds {n : ℕ} (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    let T := 1+(36/(Real.sin (Real.pi*(1/16)))^2)*Real.log (4*(l : ℝ)/ε)
    ((2*l*s : ℕ) : ℝ) ≤ 2*(l : ℝ)*T ∧
      ((5128*l*s+phaseSourceFixedGateBound n : ℕ) : ℝ) ≤
        5128*(l : ℝ)*T+phaseSourceFixedGateBound n := by
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  let T := 1+(36/(Real.sin (Real.pi*(1/16)))^2)*Real.log (4*(l : ℝ)/ε)
  have hl : 0 < l := by dsimp only [l]; omega
  have h := multiscale_phase_samples_log_bound l hl ε hε hε1
  change (s : ℝ) ≤ T at h
  constructor
  · change ((2*l*s : ℕ) : ℝ) ≤ 2*(l : ℝ)*T
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · change ((5128*l*s+phaseSourceFixedGateBound n : ℕ) : ℝ) ≤
      5128*(l : ℝ)*T+phaseSourceFixedGateBound n
    push_cast
    exact add_le_add (mul_le_mul_of_nonneg_left h (show 0 ≤ 5128*(l : ℝ) by positivity)) le_rfl

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
