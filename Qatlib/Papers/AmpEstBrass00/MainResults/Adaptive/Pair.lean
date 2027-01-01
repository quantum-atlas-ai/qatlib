/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Routine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two and four fresh circuit measurements before branching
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


def pair (neg : Bool) (hm : 2 ≤ M) (k : Fin M × Fin M → Routine) :=
  Routine.measure neg M hm (fun i => .measure neg M hm (fun j => k (i,j)))

theorem pair_eval (hN : 0 < N) (S : Finset (Fin N)) (p : ℝ) (f : ℤ → ℝ)
    (neg : Bool) (hm : 2 ≤ M) (k : Fin M × Fin M → Routine) :
    eval hN S p f (pair neg hm k) =
      p * (2*M:ℕ) + (pairLaw hN (Access.select neg S) hm).expect
        (fun z => eval hN S p f (k z)) := by
  unfold pair pairLaw
  simp_rw [observe]
  rw [average_pair,combine, fixed_average]
  push_cast
  ring

def four (hN : 0 < N) (k : Rescue N → Routine) :=
  pair false (rough_grid hN).1 fun u =>
  pair false (rough_grid hN).1 fun v => k (u,v)

theorem four_eval (hN : 0 < N) (S : Finset (Fin N)) (p : ℝ) (f : ℤ → ℝ)
    (k : Rescue N → Routine) :
    eval hN S p f (four hN k) =
      p * (4*exactCountM₀ N:ℕ) + (rescueLaw hN S).expect
        (fun z => eval hN S p f (k z)) := by
  unfold four rescueLaw roughLaw
  simp_rw [pair_eval]
  simp only [Access.select,Bool.false_eq_true,ite_false]
  rw [average_pair,combine,fixed_average]
  push_cast
  ring

theorem price_pair {X : Type} [Fintype X] (q : FinDist X) (a : ℕ) (p : ℝ)
    (c : X → ℕ) (v : X → ℝ) :
    p * (a:ℝ) + q.expect (fun x => p * c x + v x) =
      q.expect (fun x => p * ((a+c x:ℕ):ℝ) + v x) := by
  simp only [Nat.cast_add,mul_add,add_assoc]
  rw [combine q (fun _ => p * a) _,fixed_average]

end Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
