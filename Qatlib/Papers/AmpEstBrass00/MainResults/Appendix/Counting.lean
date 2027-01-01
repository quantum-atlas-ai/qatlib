/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Independent
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Preliminary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual label laws and count windows used by Approx_Count
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open AmplitudeReadoutRefined
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {N M k : ℕ}

/-- Uniform-preparation counting on a grid of at least two labels. -/
def counting (hN : 0 < N) (S : Finset (Fin N)) (hM : 2 ≤ M) : FinDist (Fin M) :=
  ⟨mass hN S hM, nonnegative hN S hM, total hN S hM⟩

/-- The finite distribution of the doubling loop, including unused labels. -/
def doubling (hN : 0 < N) (S : Finset (Fin N)) : FinDist (History N) :=
  ⟨basicApproxCountPrefixWeight hN S, prefix_nonnegative hN S,
    basicApproxCountPrefixWeight_sum hN S⟩

/-- Window for the scalar value reported by Count. -/
def close (N M k : ℕ) (t : ℝ) (z : Fin M) : Prop :=
  |estimate N z - t| ≤ nextCor4Window M k N t

theorem window (hN : 0 < N) (S : Finset (Fin N)) (hM : 2 ≤ M) (hk : 2 ≤ k) :
    1 - 1/(2*((k:ℝ)-1)) ≤ chance (counting hN S hM) (close N M k S.card) := by
  unfold chance close estimate nextCor4Window counting mass
  exact bhmt_counting_k2_window N M S hN hM k hk

theorem window_complement (hN : 0 < N) (S : Finset (Fin N)) (hM : 2 ≤ M) (hk : 2 ≤ k) :
    chance (counting hN S hM) (fun z => ¬close N M k S.card z) ≤ 1/(2*((k:ℝ)-1)) := by
  rw [exclude]
  linarith only [window hN S hM hk]

theorem count_range (N : ℕ) (z : Fin M) :
    0 ≤ estimate N z ∧ estimate N z ≤ N := by
  unfold estimate aeEstimate
  refine ⟨by positivity, ?_⟩
  exact mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)

theorem within (S : Finset (Fin N)) : (S.card:ℝ) ≤ N := by
  exact_mod_cast (show S.card ≤ N by simpa using S.card_le_univ)

theorem other (S : Finset (Fin N)) : (Sᶜ.card:ℝ) = (N:ℝ) - S.card := by
  rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using S.card_le_univ)]

theorem two_samples (hN : 0 < N) (S : Finset (Fin N)) (hM : 2 ≤ M) :
    (19:ℝ)/20 ≤ chance ((counting hN S hM).independentPair (counting hN S hM))
      (fun z => close N M 21 S.card z.1 ∧ close N M 21 S.card z.2) := by
  have h := window hN S hM (k:=21) (by decide)
  norm_num at h
  have h' := both_lower _ _ (by norm_num) (by norm_num) h h
  exact le_trans (by norm_num) h'

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
