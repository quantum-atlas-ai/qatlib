/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Passes
public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical data-table execution of the one-readout-per-grid schedule
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Table

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SparseEvo.RowOracle

variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.PreparedRelativeAeAdaptiveLaw
open Doubling

/-- Probability that a measured table lookup experiment leads to another
stage of the doubling program. -/
def proceed (hN : 0 < N) (T : Fin N → BitVec b) (v : BitVec b) (k i : ℕ) :=
  ∑ z ∈ Finset.univ.filter (fun z : Fin (adaptiveGrid i) => ¬ready k z),
    (clock hN T v (adaptiveGrid_two i)).prob z

/-- A first-stop probability in terms of earlier decisions and the final
actual value-query circuit alone. -/
theorem stop_probability (hN : 0 < N) (T : Fin N → BitVec b) (v : BitVec b)
    (k L : ℕ) (i : Fin L) (z : Fin (adaptiveGrid i.val)) :
    (program hN (hits T v) k L).prob (some ⟨i,z⟩) =
      (∏ j ∈ Finset.range i.val, proceed hN T v k j) *
        (if ready k z then (clock hN T v (adaptiveGrid_two i.val)).prob z else 0) := by
  simp_rw [proceed,clock_eq]
  rfl

/-- Suppressing later experiments when the threshold is met leaves this
probability of timeout, computed with the same value-read protocol. -/
theorem timeout_probability (hN : 0 < N) (T : Fin N → BitVec b) (v : BitVec b)
    (k L : ℕ) :
    (program hN (hits T v) k L).prob none =
      ∏ j ∈ Finset.range L, proceed hN T v k j := by
  simp_rw [proceed,clock_eq]
  rfl

/-- Count reads of the original table, including uncomputation. -/
def reads (hN : 0 < N) (v : BitVec b) {L : ℕ} (p : Report L) :=
  ∑ i ∈ Finset.range (calls p), QueryCount (sampler hN (adaptiveGrid i) v)

theorem reads_eq (hN : 0 < N) (v : BitVec b) {L : ℕ} (p : Report L) :
    reads hN v p = 2 * lookups p := by
  rw [reads,lookups,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (sampler_counts hN (adaptiveGrid_two i) v).2.1

/-- Arbitrary confidence with expected lookup cost of order √(N/t) for
fixed accuracy and confidence. In particular, k is selected independently
of the unknown input T. -/
theorem relative_reads {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ k : ℕ, 16 ≤ k ∧ ∀ (N : ℕ) (hN : 0 < N) (b : ℕ) (T : Fin N → BitVec b)
      (v : BitVec b), 0 < (hits T v).card →
      let t := (hits T v).card
      let D := program hN (hits T v) k (cap N k)
      1-δ ≤ (∑ p ∈ byTime N t c (fine N t k+1) (cap N k), D.prob p) ∧
      (∑ p, D.prob p * (reads hN v p:ℝ)) < 96*(k:ℝ)^2 * scale N t := by
  obtain ⟨k,hk,h⟩ := relative_count hc hδ
  refine ⟨k,hk,?_⟩
  intro N hN b T v ht
  obtain ⟨hu,hq,_⟩ := h N hN (hits T v) ht
  refine ⟨hu,?_⟩
  simp_rw [reads_eq,Nat.cast_mul,Nat.cast_ofNat,mul_left_comm _ (2:ℝ)]
  rw [← Finset.mul_sum]
  linarith only [hq]

end Qatlib.Papers.QSearchBoyer96.MainResults.Table
