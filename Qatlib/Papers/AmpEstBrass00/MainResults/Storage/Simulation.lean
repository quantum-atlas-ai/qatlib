/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Storage.Circuit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Measuring each branch on the same finite register
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Storage

open scoped Classical
open Real (sqrt pi)

open Real (sin)
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open AmplitudeReadoutRefined BHMTTh17
open Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
open Qatlib.Papers.AmpEstBrass00.MainResults.Access
open Qatlib.Foundations.PureStateMath
variable {M : ℕ}


open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AmpEstBrass00.MainResults.Readout
open Finset hiding pi

variable {N : ℕ} {J : Type}

def now {b : Bool} {h : 2 ≤ M} {k : Fin M → Routine}
    (e : Live N (.measure b M h k) ↪ J) : Wires M (Fin N) ↪ J :=
  Function.Embedding.inl.trans e

def after {b : Bool} {h : 2 ≤ M} {k : Fin M → Routine}
    (e : Live N (.measure b M h k) ↪ J) (j : Fin M) : Live N (k j) ↪ J :=
  ((Function.Embedding.sigmaMk (β:=fun i => Live N (k i)) j).trans
    Function.Embedding.inr).trans e

variable [Fintype J] [DecidableEq J]

/-- Execute the encoded word and measure the image of a counter event
in the common register. -/
def label (hN : 0 < N) (S : Finset (Fin N)) (b : Bool)
    (hM : 0 < M) (e : Wires M (Fin N) ↪ J) (j : Fin M) :=
  MeasureProb (Run (gate e (bit M S)) (compile e (word hN b M))
    (encoded e (input hM ⟨0,hN⟩))) ((univ.filter (fun p => p.1 = j)).map e)

/-- A query price and a terminal reward determine both statistics.
At each node the old readout labels are part of the sector address.
The code and all fixed gates are independent of the marked subset. -/
def run (hN : 0 < N) (S : Finset (Fin N)) (price : ℝ) (gain : ℤ → ℝ) :
    (r : Routine) → (Live N r ↪ J) → ℝ
  | .emit v, _ => gain v
  | .measure b m hm k, e =>
      price * (QueryCount (compile (now e) (word hN b m)):ℝ) +
      ∑ j : Fin m, label hN S b (by omega : 0 < m) (now e) j *
        run hN S price gain (k j) (after e j)

/-- Simulation on encoded registers preserves every terminal statistic
and the full expected query cost. -/
theorem simulation (hN : 0 < N) (S : Finset (Fin N)) (price : ℝ)
    (gain : ℤ → ℝ) (r : Routine) (e : Live N r ↪ J) :
    run hN S price gain r e = Adaptive.eval hN S price gain r := by
  induction r with
  | emit => rfl
  | measure b m hm k ih =>
    have hh := (count_on_code hN (by omega : 0 < m) (now e) b S).2.2.2.2
    rw [run,Adaptive.eval,(counts (now e) (word hN b m)).1]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [label,hh i,ih i (after e i)]

end Qatlib.Papers.AmpEstBrass00.MainResults.Storage
