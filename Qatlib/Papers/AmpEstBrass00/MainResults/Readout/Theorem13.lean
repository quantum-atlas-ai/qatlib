/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Readout.Theorem12
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Counting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 13 with arbitrary positive count and input sizes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Readout

open scoped Classical
open Real (sqrt pi)

open Finset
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

/-- Count uses the same label and the same distribution as Est_Amp,
with the Fourier preparation and no restriction on the input length. -/
def countLaw (hN : 0 < N) (S : Finset (Fin N)) (hM : 0 < M) :=
  law hM (qftMatrix_unitary hN) ⟨0,hN⟩ S

theorem rescale (hN : 0 < N) (t : ℝ) (M k : ℕ) :
    (N:ℝ) * radius M k (t / N) = nextCor4Window M k N t := by
  have hn : 0 < (N:ℝ) := by positivity
  have hs : sqrt (t*(N-t)) = (N:ℝ) * sqrt (t/N*(1-t/N)) := by
    have hf : t*(N-t) = (N:ℝ)^2*(t/N*(1-t/N)) := by field_simp
    rw [hf,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn.le]
  rw [radius,nextCor4Window,hs]
  ring

theorem transfer (hN : 0 < N) (S : Finset (Fin N)) (hM : 0 < M) (k : ℕ) :
    let a := MeasureProb (preparedAAState (QFTMatrix N) ⟨0,hN⟩) S
    chance (countLaw hN S hM) (close N M k S.card) =
      chance (countLaw hN S hM) (fun z => |aeEstimate M z - a| ≤ radius M k a) := by
  intro a
  congr 1
  funext z
  have hn : 0 < (N:ℝ) := by positivity
  have ha : a = (S.card:ℝ) / N := prepared_qft_mark_mass N hN S
  have hz : estimate N z - S.card = (N:ℝ)*(aeEstimate M z - S.card / (N:ℝ)) := by
    unfold estimate
    field_simp
  rw [close,hz,abs_mul,abs_of_pos hn,ha,← rescale hN _ M k,mul_le_mul_iff_right₀ hn]

theorem theorem13 (hN : 0 < N) (S : Finset (Fin N)) (hM : 0 < M) :
    let p := countLaw hN S hM
    8/pi^2 ≤ chance p (close N M 1 S.card) ∧
    (∀ k : ℕ, 2 ≤ k → 1 - 1/(2*((k:ℝ)-1)) < chance p (close N M k S.card)) ∧
    (S.card = 0 → p.prob ⟨0,hM⟩ = 1) ∧
    (S.card = N → 2 ∣ M → chance p (fun z => estimate N z = N) = 1) ∧
    QueryCount (aePaddedAECircuit M (QFTMatrix N) ⟨0,hN⟩) = M := by
  intro p
  refine ⟨?_,?_,?_,?_,(padded_query_exact_M M hM (QFTMatrix N) ⟨0,hN⟩).1⟩
  · rw [show p = countLaw hN S hM from rfl,transfer]
    exact k_one hM (qftMatrix_unitary hN) ⟨0,hN⟩ S
  · intro k hk
    rw [show p = countLaw hN S hM from rfl,transfer]
    exact k_strict hM (qftMatrix_unitary hN) ⟨0,hN⟩ S hk
  · intro ht
    apply zero_mass
    rw [prepared_qft_mark_mass,ht,Nat.cast_zero,zero_div]
  · intro ht he
    have ha : MeasureProb (preparedAAState (QFTMatrix N) ⟨0,hN⟩) S = 1 := by
      rw [prepared_qft_mark_mass,ht,div_self (by positivity)]
    have hh : (fun z : Fin M => estimate N z = N) = (fun z => aeEstimate M z = 1) := by
      funext z
      simp [estimate,mul_eq_left₀,show (N:ℝ) ≠ 0 by positivity]
    rw [hh]
    exact one_mass hM (qftMatrix_unitary hN) ⟨0,hN⟩ S ha he

end Qatlib.Papers.AmpEstBrass00.MainResults.Readout
