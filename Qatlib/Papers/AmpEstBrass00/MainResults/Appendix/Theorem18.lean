/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Certainty
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 18 with the minimal parity repair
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
open BHMTTh17

variable {N M k : ℕ}

variable {ε : ℝ} {d : (m : ℕ) → Fin m → ℤ}

/-- Step 3 is real-valued. The correction still adds at most one grid
point even when no integer conversion has been made before step 6. -/
theorem parity_price (s : ℝ) (hs : 0 ≤ s) :
    grid false s ≤ grid true s ∧ grid true s ≤ grid false s + 1 := by
  have hl := Nat.le_ceil (10 * pi * s)
  have hm := Nat.le_ceil (5 * pi * s)
  have hf := Nat.ceil_lt_add_one (show 0 ≤ 10 * pi * s by positivity)
  have ht := Nat.ceil_lt_add_one (show 0 ≤ 5 * pi * s by positivity)
  have h₁ : grid false s < grid true s + 1 := by
    have hr : (⌈10 * pi * s⌉₊:ℝ) < 2 * (⌈5 * pi * s⌉₊:ℝ) + 1 := by
      linarith only [hf,hm]
    change ⌈10 * pi * s⌉₊ < 2 * ⌈5 * pi * s⌉₊ + 1
    exact_mod_cast hr
  have h₂ : grid true s < grid false s + 2 := by
    have hr : 2 * (⌈5 * pi * s⌉₊:ℝ) < (⌈10 * pi * s⌉₊:ℝ) + 2 := by
      linarith only [ht,hl]
    change 2 * ⌈5 * pi * s⌉₊ < ⌈10 * pi * s⌉₊ + 2
    exact_mod_cast hr
  omega

theorem one_more (e : 0 < ε) (u : ε ≤ 1) (r : Record N ε) :
    cost false r ≤ cost true r ∧ cost true r ≤ cost false r + 1 := by
  have h := parity_price (selected r) (zero_le_one.trans (selected_one e u r))
  unfold cost resolution
  omega

/-- The non-endpoint conclusions actually hold for both discretizations.
The expected number of charged grid points and that of controlled marks
are sandwiched between explicit constants times the paper's S. -/
theorem relative_and_cost (hN : 0 < N) (S : Finset (Fin N))
    (h : 1 / (3 * (N:ℝ)) < ε) (u : ε ≤ 1) (hd : permissible N d) (b : Bool) :
    let e : 0 < ε := lt_trans (by positivity) h
    2/3 < success hN S e u d b ∧
    6 * nextApproxCountScale N S.card ε ≤
      (law hN S e u).expect (fun r => (pathMarks (calls b r):ℝ)) ∧
    (law hN S e u).expect (fun r => (pathMarks (calls b r):ℝ)) ≤
      (law hN S e u).expect (fun r => (cost b r:ℝ)) ∧
    (law hN S e u).expect (fun r => (cost b r:ℝ)) ≤
      9729384 * nextApproxCountScale N S.card ε := by
  intro e
  exact ⟨accuracy hN S e u hd b,cost_order hN S e u h b⟩

/-- A complete corrected Approx_Count. The four rough measurements
specify the source's reference to Exact_Count in step 4. The final grid
is rounded up to an even integer. -/
theorem theorem18_corrected (hN : 0 < N) (S : Finset (Fin N))
    (h : 1 / (3 * (N:ℝ)) < ε) (u : ε ≤ 1) (hd : permissible N d) :
    let e : 0 < ε := lt_trans (by positivity) h
    2/3 < success hN S e u d true ∧
    6 * nextApproxCountScale N S.card ε ≤
      (law hN S e u).expect (fun r => (cost true r:ℝ)) ∧
    (law hN S e u).expect (fun r => (cost true r:ℝ)) ≤
      9729384 * nextApproxCountScale N S.card ε ∧
    (S.card = 0 ∨ S.card = N → exactAnswer hN S e u d true = 1) ∧
    JointRecordOracleCostTransport (law hN S e u).prob (calls true) (cost true) := by
  intro e
  obtain ⟨ha,hl,hm,hu⟩ := relative_and_cost hN S h u hd true
  refine ⟨ha,hl.trans hm,hu,?_,account hN S e u true⟩
  rintro (hs|hs)
  · rw [card_eq_zero.mp hs]
    exact exact_empty hN e u hd true
  · have he : S = univ :=
      eq_of_subset_of_card_le (subset_univ S) (by rw [card_univ,Fintype.card_fin,hs])
    rw [he]
    exact exact_full hN e u hd

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
