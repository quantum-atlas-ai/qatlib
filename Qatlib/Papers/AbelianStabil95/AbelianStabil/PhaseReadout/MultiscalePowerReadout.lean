/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.MultiscaleReadoutLaw
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PowerAccessTrial

@[expose] public section

/-!
# Multiscale phase readout with the source power oracle

[Kitaev1995], Lemma 10. Each trial returns the same data eigenstate with the
address clean. Recording its control bit therefore gives the product law over
all scales. The gate and query counts sum over the actual trial words.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The actual trial word at an index of the complete multiscale record. -/
def multiscalePowerTrial (I : Type) [DecidableEq I] (l s : ℕ)
    (j : Fin l) (k : Fin (s + s)) : Circuit (PowerTrialIndex I l) :=
  powerTrialWord I l j (decide (s ≤ k.val))

/-- The measured control law at one index of the actual power-access
experiment is the corresponding Hadamard bit law. -/
theorem multiscale_power_trial_control_probability {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ : QState I) (φ : ℝ) (l s : ℕ)
    (hψ : Normalized ψ) (hU : U *ᵥ ψ = eigenPhase φ • ψ)
    (j : Fin l) (k : Fin (s + s)) (b : Bool) :
    (∑ p : Fin (bisectRange l + 1) × I,
      BornProb (Run (powerTrialOracle U l) (multiscalePowerTrial I l s j k)
        (cleanExponentState l (TensorState ψ (Ket false)))) (p, b)) =
      (runDist ((2 : ℝ)^j.val * φ) s k).prob b := by
  unfold multiscalePowerTrial
  rw [power_trial_word_eigenstate U ψ φ l j _ hU, runDist_prob]
  have hphase :
      eigenPhase ((2 : ℝ)^j.val * φ + if decide (s ≤ k.val) then 1 / 4 else 0) =
        runPhase ((2 : ℝ)^j.val * φ) s k := by
    by_cases hk : k.val < s
    · simp [runPhase, hk, Nat.not_le_of_lt hk]
    · simp [runPhase, hk, Nat.le_of_not_gt hk]
  rw [hphase, Fintype.sum_prod_type]
  simp only [BornProb, cleanExponentState]
  rw [Finset.sum_eq_single (0 : Fin (bisectRange l + 1))]
  · simp only [ite_true, TensorState, norm_mul, mul_pow]
    rw [← Finset.sum_mul]
    have hn : (∑ i, ‖ψ i‖ ^ 2) = 1 := hψ
    rw [hn, one_mul]
  · intro a _ ha
    simp [ha]
  · simp

/-- The point mass of the measured record of the physical trial words.
Every trial begins with address and control zero. On the data eigenstate the
amplitude after the trial factors into the same data state and the control,
so repeating the measurements multiplies the conditional bit masses. -/
def multiscalePowerRecordMass {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ : QState I) (l s : ℕ)
    (ω : MultiscalePhaseRecord l s) : ℝ :=
  ∏ j : Fin l, ∏ k : Fin (s + s),
    ∑ p : Fin (bisectRange l + 1) × I,
      BornProb (Run (powerTrialOracle U l) (multiscalePowerTrial I l s j k)
        (cleanExponentState l (TensorState ψ (Ket false)))) (p, ω j k)

/-- The physical experiment realizes the multiscale product distribution on
a normalized data eigenstate. -/
theorem multiscale_power_record_law {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ : QState I) (φ : ℝ) (l s : ℕ)
    (hψ : Normalized ψ) (hU : U *ᵥ ψ = eigenPhase φ • ψ)
    (ω : MultiscalePhaseRecord l s) :
    multiscalePowerRecordMass U ψ l s ω = (multiscalePhaseLaw φ l s).prob ω := by
  change _ = ∏ j : Fin l, (eigenphaseSampleLaw ((2 : ℝ)^j.val * φ) s).prob (ω j)
  unfold multiscalePowerRecordMass
  apply Finset.prod_congr rfl
  intro j _
  change _ = ∏ k : Fin (s + s), (runDist ((2 : ℝ)^j.val * φ) s k).prob (ω j k)
  apply Finset.prod_congr rfl
  intro k _
  exact multiscale_power_trial_control_probability U ψ φ l s hψ hU j k (ω j k)

/-- The complete schedule uses exactly `2*l*s` source power-access calls.
Its Hadamard, CNOT and quarter-phase gates cost at most `10*l*s` elementary
explicit gates. -/
theorem multiscale_power_word_counts (I : Type) [DecidableEq I] (l s : ℕ) :
    (∑ j : Fin l, ∑ k : Fin (s + s), QueryCount (multiscalePowerTrial I l s j k)) =
      2 * l * s ∧
    (∑ j : Fin l, ∑ k : Fin (s + s), GateCount (multiscalePowerTrial I l s j k)) ≤
      10 * l * s := by
  constructor
  · simp only [multiscalePowerTrial, (power_trial_word_counts _ _ _ _).1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one]
    ring
  · calc
      (∑ j : Fin l, ∑ k : Fin (s + s), GateCount (multiscalePowerTrial I l s j k)) ≤
          ∑ _j : Fin l, ∑ _k : Fin (s + s), (5 : ℕ) := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro k _
        rw [multiscalePowerTrial, (power_trial_word_counts _ _ _ _).2]
        split_ifs <;> decide
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]; ring

/-- The per-block sample budget is at most one plus the prescribed positive
constant times `log(4l/ε)`. -/
theorem multiscale_phase_samples_log_bound (l : ℕ) (hl : 0 < l)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    (multiscalePhaseSamples l ε : ℝ) ≤
      1 + (36 / (Real.sin (Real.pi * (1 / 16)))^2) * Real.log (4 * (l : ℝ) / ε) := by
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have harg : 1 ≤ 4 / (ε / (l : ℝ)) := by
    apply (le_div_iff₀ (div_pos hε hlR)).2
    have he := (div_le_iff₀ hlR).2 (by linarith only [hl1, hε1] : ε ≤ 4 * (l : ℝ))
    linarith only [he]
  have hpos : 0 ≤ 36 * Real.log (4 / (ε / (l : ℝ))) / (Real.sin (Real.pi * (1 / 16)))^2 :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg harg)) (sq_nonneg _)
  have h := (Nat.ceil_lt_add_one hpos).le
  unfold multiscalePhaseSamples
  refine h.trans_eq ?_
  rw [div_div_eq_mul_div]
  ring

/-- Kitaev's multiscale power-access experiment attains the stated wrapped
precision on a normalized data eigenstate. This event is summed over the
Born masses of the actual trial words. It has the same `2*l*s` access count
as the fresh-control schedule, where `s` is the displayed logarithmic
per-block sample threshold. -/
theorem lemma10_multiscale_power_readout {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ : QState I) (φ ε : ℝ) (n : ℕ)
    (hψ : Normalized ψ) (hU : U *ᵥ ψ = eigenPhase φ • ψ) (hε : 0 < ε) (hε1 : ε < 1) :
    let s := multiscalePhaseSamples (n + 1) ε
    (∑ ω ∈ Finset.univ.filter (fun ω : MultiscalePhaseRecord (n + 1) s =>
      ¬ WrappedPhaseWithin ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ) - 2))
        (multiscalePhaseDecode n s ω : ℝ) φ), multiscalePowerRecordMass U ψ (n + 1) s ω) ≤ ε ∧
    (∑ j : Fin (n + 1), ∑ k : Fin (s + s), QueryCount (multiscalePowerTrial I (n + 1) s j k)) =
      2 * (n + 1) * s ∧
    (∑ j : Fin (n + 1), ∑ k : Fin (s + s), GateCount (multiscalePowerTrial I (n + 1) s j k)) ≤
      10 * (n + 1) * s ∧
    (s : ℝ) ≤ 1 + (36 / (Real.sin (Real.pi * (1 / 16)))^2) * Real.log (4 * (n + 1 : ℕ) / ε) := by
  dsimp only
  let s := multiscalePhaseSamples (n + 1) ε
  obtain ⟨hq, hg⟩ := multiscale_power_word_counts I (n + 1) s
  refine ⟨?_, hq, hg, multiscale_phase_samples_log_bound (n + 1) (by omega) ε hε hε1⟩
  have h := multiscale_phase_readout_failure_le U ψ φ ε n s hU hε hε1 (by rfl)
  unfold eventMass at h
  simpa only [multiscale_power_record_law U ψ φ _ _ hψ hU] using h

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
