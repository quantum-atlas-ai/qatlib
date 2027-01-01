/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Success
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 15 for the implemented counters
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Foundations.QueryWordCore.Circuit
open BHMTTh17 AmplitudeReadoutRefined

variable {N M k : ℕ}


variable {ε : ℝ} {d : (m : ℕ) → Fin m → ℤ}

/-- Accuracy survives with or without the extra test, for every allowed
integer decoder and every density. Empty inputs return zero with certainty. -/
theorem basic_accuracy (hN : 0 < N) (S : Finset (Fin N))
    (e : 0 < ε) (u : ε ≤ 1) (hd : permissible N d) (test : Bool) :
    2/3 < probability hN S (relative ε S.card) (basic N e u d test) ∧
    (S.card = 0 → probability hN S (fun x => x = 0) (basic N e u d test) = 1) := by
  rcases Nat.eq_zero_or_pos S.card with h|h
  · rw [card_eq_zero.mp h]
    have hh : relative ε (∅ : Finset (Fin N)).card = fun x => x = 0 := by
      funext x
      simp [relative]
    rw [hh,basic_empty hN e u hd]
    norm_num
  · exact ⟨basic_positive hN S h e u hd test,fun hh => (h.ne' hh).elim⟩

theorem source_basic (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε)
    (u : ε ≤ 1) (hd : permissible N d) :
    let r := basic N e u d false
    let C := meanQueries hN S r
    2/3 < probability hN S (relative ε S.card) r ∧
    (S.card = 0 → probability hN S (fun x => x = 0) r = 1 ∧
      40*Real.pi^2/ε * sqrt N ≤ C ∧ C ≤ (9+80*Real.pi^2/ε) * sqrt N) ∧
    (0 < S.card → 7*Real.pi/2 * (1/ε) * sqrt ((N:ℝ)/S.card) ≤ C ∧
      C ≤ 2000 * (1/ε) * sqrt ((N:ℝ)/S.card)) := by
  dsimp only
  rw [unguarded_cost]
  have hx := basic_accuracy hN S e u hd false
  have hc := bhmt_basic_approx_count_expected_cost N S hN ε e u
  exact ⟨hx.1,fun h => ⟨hx.2 h,hc.1 h⟩,hc.2⟩

theorem checked_basic (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε)
    (u : ε ≤ 1) (hd : permissible N d) :
    let r := basic N e u d true
    2/3 < probability hN S (relative ε S.card) r ∧
    (S.card = 0 → probability hN S (fun x => x = 0) r = 1) ∧
    4 * Basic.size N S.card ε ≤ meanQueries hN S r ∧
    meanQueries hN S r ≤ 4000 * Basic.size N S.card ε := by
  intro r
  have hx := basic_accuracy hN S e u hd true
  exact ⟨hx.1,hx.2,guarded_order hN S e u d⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
