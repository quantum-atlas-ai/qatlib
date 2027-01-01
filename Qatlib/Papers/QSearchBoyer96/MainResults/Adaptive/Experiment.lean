/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.CountingMeasureFirst
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.Theorem13K2WindowQuan
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The measured Fourier counter used at every adaptive stage
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend

/-- Distribution for one execution, including the marked subset and the
actual phase register size. The marked count is not an input. -/
def law (hN : 0 < N) (S : Finset (Fin N)) (hP : 2 ≤ P) :=
  aeLaw P (QFTMatrix N) (⟨0,hN⟩ : Fin N) S (qftMatrix_unitary hN) hP

/-- Unrounded count read directly from the Fourier label. -/
def estimate (N : ℕ) (z : Fin P) : ℝ := N * aeEstimate P z

/-- Eq. (4) with the sharper finite population correction. Multiplying
the phase tolerance by k also gives a useful tail bound. -/
def radius (N t P k : ℕ) : ℝ :=
  2*pi*k*sqrt ((t:ℝ)*(N-t:ℝ))/P + pi^2*k^2*N/(P:ℝ)^2

/-- Labels in an explicit error window around the true count. -/
def good (N t P k : ℕ) := Finset.univ.filter fun z : Fin P =>
  |estimate N z - t| ≤ radius N t P k

/-- The register law agrees with the physical Born probabilities of the
counted query circuit. -/
theorem born (hN : 0 < N) (S : Finset (Fin N)) (hP : 2 ≤ P) (z : Fin P) :
    (law hN S hP).prob z =
      MeasureProb (sourceCountingOutput N P hN hP S) {p | p.1 = z} :=
  (source_counting_actual_born N P hN hP S).2.1 z

/-- Every invocation of the sampler pays for its own register size. -/
theorem counted (hN : 0 < N) (S : Finset (Fin N)) (hP : 2 ≤ P) :
    QueryCount (countedAECircuit P (QFTMatrix N) (⟨0,hN⟩ : Fin N)) = P - 1 ∧
    GateCount (countedAECircuit P (QFTMatrix N) (⟨0,hN⟩ : Fin N)) = 5*(P-1)+3 ∧
    IsUnitaryCircuit (countedAECircuit P (QFTMatrix N) (⟨0,hN⟩ : Fin N)) := by
  obtain ⟨hq,hg,hu,_⟩ := actual_counted_fourier_sampling_support N P hN hP S
  exact ⟨hq,hg,hu⟩

/-- The success probability for one stage of the two-pass calculation. -/
theorem window (hN : 0 < N) (S : Finset (Fin N)) (hP : 2 ≤ P) :
    8 / pi^2 ≤ ∑ z ∈ good N S.card P 1, (law hN S hP).prob z := by
  simpa only [law,good,radius,estimate,Nat.cast_one,mul_one,one_pow] using
    (actual_counted_fourier_sampling_support N P hN hP S).2.2.2

/-- Higher confidence at the corresponding wider error radius. -/
theorem wide (hN : 0 < N) (S : Finset (Fin N)) (hP : 2 ≤ P) (hk : 2 ≤ k) :
    1 - 1/(2*((k:ℝ)-1)) ≤ ∑ z ∈ good N S.card P k, (law hN S hP).prob z :=
  bhmt_counting_k2_window N P S hN hP k hk

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive
