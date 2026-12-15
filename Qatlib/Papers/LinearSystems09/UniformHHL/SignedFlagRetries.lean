/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Solvers.HhlAlgorithms.UniformHHL.OffGridSignedHHL
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

/-!
# Capped first-flag readout for signed HHL

[HarrowHassidimLloyd2009], §II and Appendix A.1, obtain the solution on a
successful flag. The underlying uniform-phase word here treats positive and
negative eigenvalues with the signed reciprocal filter. Independent fresh
executions permit a fixed failure budget: stop at the first successful flag
or after the specified cap. The accepted output has the original
postselected distribution, and the ledger charges the actual counted word
on every attempted run. This is a repeated-readout resource bound.

[Fixed source, pp. 3 and 6](https://arxiv.org/pdf/0811.3171v3#page=6).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Qatlib.Concepts.HhlAlgorithms.UniformHHL
open Qatlib.Concepts.HhlAlgorithms.SinEnvProgram
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.SketchArith.GramAction

namespace Qatlib.Papers.LinearSystems09.UniformHHL

/-- Probability of obtaining an accepted event by the cap. Each fresh trial
has flag probability p and the conditional event probability q. -/
def signedFirstFlagEventMass (p q : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => p * q + (1 - p) * signedFirstFlagEventMass p q k

/-- Independent fresh copies preserve the conditional event law after stopping. -/
theorem signed_first_flag_event_mass (p q : ℝ) (k : ℕ) :
    signedFirstFlagEventMass p q k = (1 - (1 - p) ^ k) * q := by
  induction k with
  | zero => simp [signedFirstFlagEventMass]
  | succ k ih =>
    rw [signedFirstFlagEventMass, ih, pow_succ]
    ring

/-- The attempt cap for target failure probability ρ and signed spectral floor d. -/
def signedFlagAttemptCap (d ρ : ℝ) : ℕ := ⌈4 * Real.log (1 / ρ) / d ^ 2⌉₊

private theorem signed_flag_failure_bound {d ρ p : ℝ} (hd : 0 < d)
    (hρ : 0 < ρ) (hp : d ^ 2 / 4 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) ^ signedFlagAttemptCap d ρ ≤ ρ := by
  let k := signedFlagAttemptCap d ρ
  have hceil : 4 * Real.log (1 / ρ) / d ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hmul : Real.log (1 / ρ) ≤ (d ^ 2 / 4) * (k : ℝ) := by
    have h := (div_le_iff₀ (sq_pos_of_pos hd)).mp hceil
    nlinarith
  have hpMul := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) k)
  have hbase : 1 - p ≤ Real.exp (-p) := by
    linarith [Real.add_one_le_exp (-p)]
  calc
    (1 - p) ^ k ≤ (Real.exp (-p)) ^ k := pow_le_pow_left₀ (by linarith) hbase _
    _ = Real.exp (-(p * (k : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log (1 / ρ)) := Real.exp_le_exp.mpr (by linarith)
    _ = ρ := by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hρ), one_div, inv_inv]

set_option maxHeartbeats 1000000 in
/-- The actual signed finite-grid word has an input-independent confidence cap.
Its accepted state retains the signed solution error bound, and an arbitrary
accepted event retains the one-run conditional distribution. -/
theorem signed_uniform_hhl_capped_readout
    (D M : ℕ) (hM : 2 ≤ M) (eig : Fin D → ℝ) (V B : Operator D)
    (j : Fin D) (d η ρ : ℝ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) (hd : 0 < d) (hη : 0 < η)
    (hηd : η ≤ d / 2) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (heig : ∀ i, d ≤ |eig i| ∧ |eig i| ≤ 1 / 4)
    (hbudget : 4096 / (d ^ 2 * η ^ 4) ≤ (M : ℝ)) :
    let word := uniformHHLWord M d B
    let out := uniformHHLRun M hM (continuousHHLOracle eig V) d B j
    let S := Finset.univ.filter (fun p : Fin M × (Bool × (Bool × Fin D)) => p.2.2.1 = true)
    let p := MeasureProb out S
    let k := signedFlagAttemptCap d ρ
    0 < k ∧ (1 - p) ^ k ≤ ρ ∧
    ‖toEuclidean_fromVec (PostMeasure out S - uniformHHLSolutionTarget M hM eig V B j)‖
      ≤ 2 * η / d ∧
    (∀ T : Finset (Fin M × (Bool × (Bool × Fin D))),
      signedFirstFlagEventMass p (MeasureProb (PostMeasure out S) T) k =
        (1 - (1 - p) ^ k) * MeasureProb (PostMeasure out S) T) ∧
    (∀ attempted ≤ k, attempted * adjointQueryCount word ≤ k * (2 * (M - 1)) ∧
      attempted * adjointGateCount word ≤ k * (4 * (M - 1) + 6)) := by
  dsimp only
  have hread := uniform_offgrid_signed_hhl_born_and_solution D M hM eig V B j d η
    hV hB hd hη hηd heig hbudget
  have hnorm' := uniformHHLRun_norm M hM (continuousHHLOracle eig V) B j d
    (continuous_hhl_oracle_unitary eig V hV) hB hd
  have hnorm : Normalized (uniformHHLRun M hM (continuousHHLOracle eig V) d B j) := by
    have hsq := norm_toEuclidean_fromVec_sq (uniformHHLRun M hM (continuousHHLOracle eig V) d B j)
    rw [hnorm', one_pow] at hsq
    exact hsq.symm
  have hlog : 0 < Real.log (1 / ρ) := Real.log_pos ((lt_div_iff₀ hρ).2 (by simpa using hρ1))
  have hk : 0 < signedFlagAttemptCap d ρ := Nat.ceil_pos.mpr (by positivity)
  refine ⟨hk, signed_flag_failure_bound hd hρ hread.1 (measureProb_le_one hnorm _),
    hread.2.2, fun _ => signed_first_flag_event_mass _ _ _, ?_⟩
  intro attempted hatt
  have hledger := uniform_hhl_actual_legal_forward_inverse_ledger D M d B hM hd hB
  rw [hledger.2.1, hledger.2.2]
  exact ⟨Nat.mul_le_mul_right _ hatt, Nat.mul_le_mul_right _ hatt⟩

end Qatlib.Papers.LinearSystems09.UniformHHL
