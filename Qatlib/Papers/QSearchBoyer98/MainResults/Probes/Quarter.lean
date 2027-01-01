/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Probes.Minimax
public import Qatlib.Papers.QSearchBoyer98.MainResults.Endpoints
public import Qatlib.Papers.QSearchBoyer98.MainResults.VerifiedClassicalRetry
public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Search
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One quantum iteration versus two classical sampling protocols
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Probes

open scoped Classical
open Finset

variable {N P Q k t : ℕ}


open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SparseEvo.RowOracle
open Qatlib.Papers.QSearchBoyer96.MainResults.Table
open Qatlib.Concepts.SearchStopping.KnownCount


open Qatlib.Concepts.StoppingCore.BranchCostCore
open Qatlib.Concepts.StoppingCore.BranchCostCore.GeneralExecution

/-- With no requirement to verify the final index, the entire sequence
of misses and the last guess can still be avoided below N-t probes. -/
theorem guess (u : ℕ → Fin N) (i : Fin N) (hk : k < N-t) :
    ∃ A ∈ tables N t, Disjoint A (seen u k) ∧ i ∉ A := by
  let S := insert i (seen u k)
  have h : S.card ≤ k+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (seen_le _ _) 1)
  have hc : t ≤ Sᶜ.card := by
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨A,ha,he⟩ := exists_subset_card_eq hc
  exact ⟨A,mem_powersetCard.mpr ⟨subset_univ _,he⟩,
    disjoint_left.mpr (fun j hj hu => mem_compl.mp (ha hj) (mem_insert_of_mem hu)),
    fun hi => mem_compl.mp (ha hi) (mem_insert_self _ _)⟩

/-- Worst-case classical probing needs exponentially many reads in
the number of address bits, including with a final unverified guess. -/
theorem exponential (n : ℕ) (u : ℕ → Fin (2^(n+2))) (i : Fin (2^(n+2)))
    (hk : k < 3*2^n) :
    ∃ A ∈ tables (2^(n+2)) (2^n), Disjoint A (seen u k) ∧ i ∉ A :=
  guess u i (by rw [pow_add]; norm_num; omega)

/-- With-replacement sampling costs four on average. The uniformly
permuted order costs strictly less on the very same input. The quantum
word is the two-read implementation with uncomputation. -/
theorem comparison [NeZero N] {b : ℕ} (T : Fin N → BitVec b) (v : BitVec b)
    (h : 4*(hits T v).card = N) :
    let A := hits T v
    QueryCount (search (Fin N) v 1) = 2 ∧
      MeasureProb (Run (fetch T) (search (Fin N) v 1) (clean b (Uniform (Fin N))))
        (A ×ˢ univ) = 1 ∧
      generalUnboundedTime (branchClockNext (classicalVerifiedNext A))
        (branchClockEmbed (Sum.inr ())) = ENNReal.ofReal 4 ∧
      (∑ σ : Equiv.Perm (Fin N), (probes (order σ) A:ℝ)) /
        Fintype.card (Equiv.Perm (Fin N)) = 4 - 3/((A.card:ℝ)+1) ∧
      benchmark N A.card < 4 := by
  have hn : 0 < Fintype.card (Fin N) := Fintype.card_pos
  have ha : 0 < (hits T v).card := by have := NeZero.ne N; omega
  refine ⟨(search_counts hn v 1).2.1,?_,?_,quarter _ h⟩
  · rw [search,probability,predicate]
    exact (actual_quarter_density hn _ (by simpa using h)).2
  · rw [(classical_verified_retry _ ha).2.2.2,Fintype.card_fin]
    congr 1
    rw [div_eq_iff (by positivity)]
    exact_mod_cast h.symm

end Qatlib.Papers.QSearchBoyer98.MainResults.Probes
