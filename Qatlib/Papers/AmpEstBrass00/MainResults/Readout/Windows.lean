/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Readout.AnyGrid
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Averages
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Amplitude error windows for every positive clock size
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
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N M k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

/-- The amplitude radius in Theorem 12. -/
def radius (M k : ℕ) (a : ℝ) :=
  2*pi*(k:ℝ)*sqrt (a*(1-a)) / M + (k:ℝ)^2*pi^2/(M:ℝ)^2

theorem small_clock (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I)
    (hk : 0 < k) :
    let a := MeasureProb (preparedAAState A j) S
    chance (law (M:=1) (by decide) hA j S) (fun z => |aeEstimate 1 z - a| ≤ radius 1 k a) = 1 := by
  intro a
  have hz : 0 ≤ a := measureProb_nonneg _ _
  have hu : a ≤ 1 := measureProb_le_one ((prepared_aa_reflection_and_access A j S hA).2.1) _
  have h : 1 ≤ radius 1 k a := by
    unfold radius
    rw [Nat.cast_one,one_pow,div_one,div_one]
    exact le_add_of_nonneg_of_le (by positivity) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by exact_mod_cast hk)) (one_le_pow₀ (by linarith only [Real.pi_gt_three])))
  have ok (z : Fin 1) : |aeEstimate 1 z - a| ≤ radius 1 k a := by
    rw [Subsingleton.elim z 0]
    simpa [aeEstimate,abs_of_nonneg hz] using hu.trans h
  simpa [chance,ok] using (law (M:=1) (by decide) hA j S).sum_one

theorem k_one (hM : 0 < M) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (S : Finset I) :
    let a := MeasureProb (preparedAAState A j) S
    8 / pi^2 ≤ chance (law hM hA j S) (fun z => |aeEstimate M z - a| ≤ radius M 1 a) := by
  intro a
  rcases eq_or_ne M 1 with rfl|h
  · rw [small_clock hA j S (by decide : 0 < 1),div_le_iff₀ (by positivity)]
    nlinarith only [Real.pi_gt_three]
  · have ht : 2 ≤ M := by omega
    rw [same ht]
    simpa only [chance,radius,Nat.cast_one,one_pow,mul_one,one_mul,a] using!
      (prepared_ae_bhmt_error_and_endpoints M ht A j S hA).1

theorem k_strict (hM : 0 < M) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (S : Finset I) (hk : 2 ≤ k) :
    let a := MeasureProb (preparedAAState A j) S
    1 - 1/(2*((k:ℝ)-1)) <
      chance (law hM hA j S) (fun z => |aeEstimate M z - a| ≤ radius M k a) := by
  intro a
  rcases eq_or_ne M 1 with rfl|h
  · rw [small_clock hA j S (by omega : 0 < k)]
    have hp : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
    exact sub_lt_self _ (by positivity)
  · have ht : 2 ≤ M := by omega
    rw [same ht]
    exact preparedAeWindow_strict M A j S ht hA k hk

theorem zero_mass (hM : 0 < M) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (S : Finset I) (ha : MeasureProb (preparedAAState A j) S = 0) :
    (law hM hA j S).prob ⟨0,hM⟩ = 1 := by
  rcases eq_or_ne M 1 with rfl|h
  · simpa only [Fin.sum_univ_one] using! (law hM hA j S).sum_one
  · have ht : 2 ≤ M := by omega
    rw [same ht]
    exact (prepared_ae_bhmt_error_and_endpoints M ht A j S hA).2.1 ha

theorem one_mass (hM : 0 < M) (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I)
    (S : Finset I) (ha : MeasureProb (preparedAAState A j) S = 1) (he : 2 ∣ M) :
    chance (law hM hA j S) (fun z => aeEstimate M z = 1) = 1 := by
  have ht := Nat.le_of_dvd hM he
  rw [same ht]
  exact (prepared_ae_bhmt_error_and_endpoints M ht A j S hA).2.2 ha he

end Qatlib.Papers.AmpEstBrass00.MainResults.Readout
