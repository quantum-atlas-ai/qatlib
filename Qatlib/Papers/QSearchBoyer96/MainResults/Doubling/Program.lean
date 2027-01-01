/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Reach
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite joint distribution and terminal labels of the doubling program
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.PreparedRelativeAeAdaptiveLaw

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- A terminal pair records the first stopping index and its actual label.
The none branch is the explicit timeout after L calls. -/
abbrev Report (L : ℕ) := Option (Σ i : Fin L, Fin (adaptiveGrid i.val))

/-- Fresh experiments run only after the preceding decisions to continue. -/
def program (hN : 0 < N) (S : Finset (Fin N)) (k L : ℕ) : FinDist (Report L) where
  prob
    | none => reach hN S k L
    | some p => atom hN S k p.1.val p.2
  nonneg
    | none => reach_nonneg hN S k L
    | some p => atom_nonneg hN S k p.1.val p.2
  sum_one := by
    rw [Fintype.sum_option,Fintype.sum_sigma]
    change reach hN S k L + (∑ i : Fin L, ∑ z, atom hN S k i.val z) = _
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ z, atom hN S k i z)]
    exact exhausted hN S k L

/-- Return zero on timeout and the observed real-valued estimate otherwise. -/
def report (N : ℕ) {L : ℕ} : Report L → ℝ
  | none => 0
  | some p => estimate N p.2

/-- The number of charged calls includes the trigger or the entire prefix
up to timeout. -/
def calls {L : ℕ} : Report L → ℕ
  | none => L
  | some p => p.1.val + 1

variable (hN : 0 < N) (S : Finset (Fin N)) (k L : ℕ)

/-- On a table with no solutions, timeout with output zero is certain. -/
theorem empty (hk : 0 < k) (hS : S.card = 0) :
    (program hN S k L).prob none = 1 ∧ report N (none : Report L) = 0 :=
  ⟨empty_reach hN S k L hk hS,rfl⟩

/-- Sum any observable over possible actual stopping times and labels. -/
theorem weighted (F : Report L → ℝ) :
    ∑ p, (program hN S k L).prob p * F p =
      reach hN S k L * F none +
        ∑ i : Fin L, ∑ z, atom hN S k i.val z * F (some ⟨i,z⟩) := by
  rw [Fintype.sum_option,Fintype.sum_sigma]
  rfl

/-- Pushing the program law to the number of calls displays every first-hit
probability and the last timeout explicitly. -/
theorem by_calls (f : ℕ → ℝ) :
    ∑ p, (program hN S k L).prob p * f (calls p) =
      reach hN S k L * f L + ∑ i ∈ Finset.range L,
        (reach hN S k i - reach hN S k (i+1)) * f (i+1) := by
  rw [weighted hN S k L (fun p => f (calls p))]
  rw [← Fin.sum_univ_eq_sum_range]
  refine congrArg (reach hN S k L * f L + ·) (Finset.sum_congr rfl fun i _ => ?_)
  change (∑ z, atom hN S k i.val z * f (i.val+1)) = _
  rw [← Finset.sum_mul,atom_total]

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
