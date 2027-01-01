/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Branch
public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Loop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Operational interpretation of both final grid choices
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


variable {ε : ℝ}

/-- The description of Approx_Count contains no marked set or hidden
count. Its only access to the input is through the ordinary bit query. -/
def approximate (hN : 0 < N) (e : 0 < ε) (u : ε ≤ 1) (d : (m : ℕ) → Fin m → ℤ)
    (b : Bool) :=
  loop N (after hN e u d b) 0 (basicApproxCountLoopCap N)

theorem evaluate (hN : 0 < N) (S : Finset (Fin N)) (p : ℝ) (f : ℤ → ℝ)
    (e : 0 < ε) (u : ε ≤ 1) (d : (m : ℕ) → Fin m → ℤ) (b : Bool) :
    eval hN S p f (approximate hN e u d b) =
      (law hN S e u).expect (fun r =>
        p * (spent N r.1:ℝ) + (p * ((2 * complementGrid ε:ℕ):ℝ) +
          (p * (fallbackCost r:ℝ) + eval hN S p f (decode d _ (resolution_two e u b r))))) := by
  rw [approximate,loop_average,law,average_pair]
  congr 1
  funext ω
  rw [after_eval,combine _ (fun _ => p * (spent N ω:ℝ)) _,fixed_average]
  simp_rw [last_record e u d b]

theorem price (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (d : (m : ℕ) → Fin m → ℤ) (b : Bool) :
    meanQueries hN S (approximate hN e u d b) =
      (law hN S e u).expect (fun r => (cost b r:ℝ)) := by
  rw [meanQueries,evaluate]
  congr 1
  funext r
  have hh := measured hN S d _ (resolution_two e u b r)
  unfold meanQueries at hh
  rw [hh]
  simp only [one_mul,cost,Nat.cast_add,add_assoc]

theorem event (hN : 0 < N) (S : Finset (Fin N)) (E : ℤ → Prop) (e : 0 < ε) (u : ε ≤ 1)
    (d : (m : ℕ) → Fin m → ℤ) (b : Bool) :
    probability hN S E (approximate hN e u d b) =
      (law hN S e u).expect (fun r =>
        chance (counting hN S (resolution_two e u b r))
          (fun x => E (d (resolution b r) x))) := by
  rw [probability,evaluate]
  simp only [zero_mul,zero_add]
  congr 1
  funext r
  exact terminal hN S E d _ (resolution_two e u b r)

def relative (ε : ℝ) (t : ℕ) (x : ℤ) := |(x:ℝ)-t| ≤ ε*t

theorem relative_event (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (d : (m : ℕ) → Fin m → ℤ) (b : Bool) :
    probability hN S (relative ε S.card) (approximate hN e u d b) =
      success hN S e u d b :=
  event hN S _ e u d b

theorem exact_event_approx (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (d : (m : ℕ) → Fin m → ℤ) (b : Bool) :
    probability hN S (fun x => x = S.card) (approximate hN e u d b) =
      exactAnswer hN S e u d b :=
  event hN S _ e u d b

end Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
