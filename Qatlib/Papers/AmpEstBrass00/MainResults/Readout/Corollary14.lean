/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Readout.Theorem13
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Rounding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Corollary 14 for all admissible integer decoders
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Readout

open scoped Classical
open Real (sqrt pi)

open Finset hiding pi
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.WalkSearch.QuantumAccess
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open AePaddingOutputTransport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix AmplitudeReadoutRefined

variable {N M k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem grid_pos (hN : 0 < N) : 0 < approxCountCor14Grid N :=
  Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem error_bound (hN : 0 < N) (S : Finset (Fin N))
    {d : (m : ℕ) → Fin m → ℤ} (hd : permissible N d)
    (z : Fin (approxCountCor14Grid N)) (hz : close N _ 1 S.card z) :
    |(d _ z:ℝ)-S.card| < 2*pi*sqrt ((S.card:ℝ)*((N:ℝ)-S.card)/N) + 11 := by
  have ht : 0 ≤ (S.card:ℝ)*((N:ℝ)-S.card) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (within S))
  have h := Real.sqrt_pos.mpr (by positivity : 0 < (N:ℝ))
  have hg : sqrt N ≤ (approxCountCor14Grid N:ℝ) := Nat.le_ceil _
  have h₁ := div_le_div_of_nonneg_left (by positivity :
    0 ≤ 2*pi*sqrt ((S.card:ℝ)*((N:ℝ)-S.card))) h hg
  have h₂ : pi^2*N / (approxCountCor14Grid N:ℝ)^2 ≤ pi^2 := by
    have hm := h.trans_le hg
    rw [div_le_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)).symm.le.trans
      (pow_le_pow_left₀ h.le hg 2)
  have h₃ : pi^2 + 2/3 < 11 := by nlinarith only [Real.pi_lt_d2,Real.pi_pos]
  apply lt_of_le_of_lt (abs_sub_le _ (estimate N z) _)
  rw [close,nextCor4Window,Nat.cast_one,one_pow,mul_one,mul_one] at hz
  rw [Real.sqrt_div ht, ← mul_div_assoc]
  linarith only [hd _ z,h₁,h₂,h₃,hz]

theorem corollary14 (hN : 0 < N) (S : Finset (Fin N))
    {d : (m : ℕ) → Fin m → ℤ} (hd : permissible N d) :
    let m := approxCountCor14Grid N
    8/pi^2 ≤ chance (countLaw hN S (grid_pos hN)) (fun z =>
      |(d m z:ℝ)-S.card| < 2*pi*sqrt ((S.card:ℝ)*((N:ℝ)-S.card)/N) + 11) ∧
    QueryCount (aePaddedAECircuit m (QFTMatrix N) ⟨0,hN⟩) = m ∧
    (∀ z, (countLaw hN S (grid_pos hN)).prob z =
      MeasureProb (Run (aeControlledGate m (preparedMark S))
        (aePaddedAECircuit m (QFTMatrix N) ⟨0,hN⟩) (input (grid_pos hN) ⟨0,hN⟩))
        (univ.filter (fun p => p.1 = z))) := by
  intro m
  exact ⟨(theorem13 hN S (grid_pos hN)).1.trans (subevent _ (error_bound hN S hd)),
    (padded_query_exact_M _ (grid_pos hN) _ _).1,
    born (grid_pos hN) (qftMatrix_unitary hN) ⟨0,hN⟩ S⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.Readout
