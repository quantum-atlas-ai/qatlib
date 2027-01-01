/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Strike.Window

@[expose] public section

/-!
# A bounded search for a single new solution with a geometric failure bound
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Strike

open Real (pi sqrt)
open scoped ENNReal
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Search
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.HeuristicQSearchReceipt
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

/-- Repeat the same finite window until the first verified success or a
fixed number of rounds. The full law keeps the two cost counters. -/
def trials (l k : ℕ) (F : X → Bool) :=
  windowLoop (uniformGate X) (uniform_unitary X) (seed X) (sourceMarked F)
    (fun _ => sourceQSearchRound (uniformGate X) (uniform_unitary X) (seed X) (sourceMarked F) l)
    k 0

/-- Only the measured optional address is needed by the next search. -/
def attempt (l k : ℕ) (F : X → Bool) : PMF (Option X) :=
  (trials l k F).map Prod.fst

/-- Every reported address is marked, including on the empty input where
no address can be returned. -/
theorem verifiable (l k : ℕ) (F : X → Bool) (x : X) (hx : some x ∈ (attempt l k F).support) :
    F x = true := by
  obtain ⟨r, hr, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  have hm := windowLoop_shape (uniformGate X) (uniform_unitary X) (seed X) (sourceMarked F)
    (fun _ => sourceQSearchRound (uniformGate X) (uniform_unitary X) (seed X) (sourceMarked F) l)
    (fun _ out ho => windowRound_shape _ _ _ _ _ _ _ _ out ho) k 0 r hr x he
  exact (Finset.mem_filter.mp hm).2

private theorem constant_fail (p : ℝ≥0∞) (k j : ℕ) :
    reachMass (fun _ => p) j k = p^k := by
  induction k generalizing j with
  | zero => simp [reachMass_zero]
  | succ k ih => rw [reachMass_succ, ih, pow_succ']

/-- The bound counts failure after all rounds, without conditioning on the
first successful execution. -/
theorem fails (k : ℕ) (F : X → Bool) {l : ℕ}
    (hm : sqrt (Fintype.card X) ≤ qSearchWindow l)
    (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ Fintype.card X) :
    attempt l k F none ≤ (ENNReal.ofReal (3 / 4)) ^ k := by
  have he : attempt l k F none = event (trials l k F) (fun out => out.1 = none) := by
    rw [attempt, PMF.map_apply]
    unfold event expectation
    exact tsum_congr fun r => by
      simp only [mul_ite, mul_one, mul_zero, eq_comm (a := none)]
  rw [he, trials, LedgerBridge.windowLoop_none_eq_reachMass, constant_fail]
  exact pow_le_pow_left' (single F hm hp ht) _

end Qatlib.Papers.QCounting98.MainResults.Strike
