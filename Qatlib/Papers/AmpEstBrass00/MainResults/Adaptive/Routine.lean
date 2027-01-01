/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Access.Value
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Charges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adaptive counters with executed bit-oracle queries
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
open Qatlib.Papers.AmpEstBrass00.MainResults.Access
open Qatlib.Foundations.QueryWordCore.Circuit
open BHMTTh17 AmplitudeReadoutRefined

variable {N M k : ℕ}


/-- Classical control between fresh registers. Each nonterminal node
specifies one finite count, and the measured label alone selects the
remaining circuit. The tree is independent of the unknown set. -/
inductive Routine where
  | emit (value : ℤ)
  | measure (neg : Bool) (m : ℕ) (hm : 2 ≤ m) (next : Fin m → Routine)

/-- Expected terminal reward plus a price per actual Boolean evaluation.
Setting the price to zero computes an output statistic. A price of one
and zero reward compute the expected number of ordinary bit queries. -/
def eval (hN : 0 < N) (S : Finset (Fin N)) (price : ℝ) (gain : ℤ → ℝ) : Routine → ℝ
  | .emit a => gain a
  | .measure neg m hm next =>
      price * (QueryCount (word hN neg m):ℝ) +
      ∑ i : Fin m, read hN S neg (by omega : 0 < m) i * eval hN S price gain (next i)

def meanQueries (hN : 0 < N) (S : Finset (Fin N)) :=
  eval hN S 1 (fun _ => 0)

def probability (hN : 0 < N) (S : Finset (Fin N)) (E : ℤ → Prop) :=
  eval hN S 0 (fun x => if E x then 1 else 0)

theorem observe (hN : 0 < N) (S : Finset (Fin N)) (p : ℝ) (f : ℤ → ℝ)
    (neg : Bool) (hm : 2 ≤ M) (next : Fin M → Routine) :
    eval hN S p f (.measure neg M hm next) =
      p * M + (counting hN (Access.select neg S) hm).expect
        (fun i => eval hN S p f (next i)) := by
  rw [eval,(word_cost hN neg (by omega : 0 < M)).1,FinDist.expect]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [word_law]
  rfl

theorem normalized (hN : 0 < N) (S : Finset (Fin N)) (r : Routine) :
    probability hN S (fun _ => True) r = 1 := by
  unfold probability
  induction r with
  | emit a => simp [eval]
  | measure neg m hm next ih =>
    rw [observe]
    simp only [ih,fixed_average,zero_mul,zero_add]

/-- The integer decoder is a classical function of the last grid and label. -/
def decode (d : (m : ℕ) → Fin m → ℤ) (m : ℕ) (h : 2 ≤ m) : Routine :=
  .measure false m h (fun i => .emit (d m i))

theorem readout (hN : 0 < N) (S : Finset (Fin N)) (p : ℝ) (f : ℤ → ℝ)
    (d : (m : ℕ) → Fin m → ℤ) (m : ℕ) (hm : 2 ≤ m) :
    eval hN S p f (decode d m hm) =
      p*m + (counting hN S hm).expect (fun i => f (d m i)) := by
  rw [decode,observe]
  simp only [Access.select,Bool.false_eq_true,ite_false,eval]

theorem terminal (hN : 0 < N) (S : Finset (Fin N)) (E : ℤ → Prop)
    (d : (m : ℕ) → Fin m → ℤ) (m : ℕ) (hm : 2 ≤ m) :
    probability hN S E (decode d m hm) =
      chance (counting hN S hm) (fun i => E (d m i)) := by
  rw [probability,readout,zero_mul,zero_add,of_indicator]

theorem measured (hN : 0 < N) (S : Finset (Fin N))
    (d : (m : ℕ) → Fin m → ℤ) (m : ℕ) (hm : 2 ≤ m) :
    meanQueries hN S (decode d m hm) = m := by
  rw [meanQueries,readout,fixed_average,one_mul,add_zero]

end Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
