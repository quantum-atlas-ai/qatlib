/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Success
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.CountingOracleTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparison grids actually charged by Approx_Count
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

variable {ε : ℝ}

/-- Read the four optional samples only above the trigger threshold. -/
def fallbackCost (r : Record N ε) :=
  if sqrt (N:ℝ) < proposal r then 4 * exactCountM₀ N else 0

/-- List the executed dyadic grids, both complement calls, the optional
rough counts and the final measurement in their execution order. -/
def calls (b : Bool) (r : Record N ε) : List ℕ :=
  recordGrids (fun l : Fin (basicApproxCountLoopCap N) => 2 * 2^l.val)
      (basicApproxCountExecFlag N r.1) (complementGrid ε) ++
    [complementGrid ε] ++
    (if sqrt (N:ℝ) < proposal r then List.replicate 4 (exactCountM₀ N) else []) ++
    [resolution b r]

/-- Cost in the source convention of charging one slot per grid point. -/
def cost (b : Bool) (r : Record N ε) :=
  spent N r.1 + 2 * complementGrid ε + fallbackCost r + resolution b r

theorem cost_eq (b : Bool) (r : Record N ε) : cost b r = (calls b r).sum := by
  simp only [cost, calls, List.sum_append, recordGrids_sum, List.sum_singleton, spent,
    basicApproxCountExecFlag, decide_eq_true_eq, fallbackCost]
  split <;> simp [List.replicate] <;> omega

theorem call_two (hN : 0 < N) (e : 0 < ε) (u : ε ≤ 1) (b : Bool)
    (r : Record N ε) {g : ℕ} (h : g ∈ calls b r) : 2 ≤ g := by
  simp only [calls,List.mem_append,List.mem_singleton,mem_recordGrids_iff] at h
  rcases h with (((hg|⟨l,_,hg⟩)|hg)|hg)|hg
  · exact hg.symm ▸ complement_two e u
  · rw [hg]
    have hp : 0 < (2:ℕ)^l.val := by positivity
    omega
  · exact hg.symm ▸ complement_two e u
  · split at hg
    · have he : g = exactCountM₀ N := by simpa using hg
      rw [he]
      exact (rough_grid hN).1
    · simp at hg
  · rw [hg]
    exact resolution_two e u b r

theorem path_two (l : List ℕ) (h : ∀ m ∈ l, 2 ≤ m) :
    pathMarks l ≤ l.sum ∧ l.sum ≤ 2 * pathMarks l := by
  induction l with
  | nil => simp [pathMarks]
  | cons a l ih =>
    have ha := h a (by simp)
    have hi := ih (fun m hm => h m (by simp [hm]))
    simp only [pathMarks, List.map_cons,List.sum_cons] at hi ⊢
    omega

theorem charged (hN : 0 < N) (e : 0 < ε) (u : ε ≤ 1) (b : Bool) (r : Record N ε) :
    pathMarks (calls b r) ≤ cost b r ∧ cost b r ≤ 2 * pathMarks (calls b r) := by
  rw [cost_eq]
  exact path_two _ fun _ => call_two hN e u b r

/-- The grid budget also determines preparation accesses, controlled
marks and the fixed-gate ledger of the existing query model. -/
theorem account (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (b : Bool) :
    JointRecordOracleCostTransport (law hN S e u).prob (calls b) (cost b) :=
  jointRecordOracleCostTransport_of_one_le _ _ _
    (fun r _ h => le_trans (by decide : 1 ≤ 2) (call_two hN e u b r h)) (cost_eq b)

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
