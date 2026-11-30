/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Reversible weighted cut queries and contraction budgets

[LeeSanthaZhang2020], Definition 19 and Lemma 21, recover a disjoint
cross weight from three cut values. We verify the identity for
symmetric natural weights and give a reversible modular answer register.
For Theorems 44 and 51 we prove the halving and per-round query accounting
from their stated successful-round invariants.

[Paper](https://arxiv.org/pdf/2007.08285v2)
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.GraphCut20

variable {V : Type*}

/-- Weight of edges across two disjoint vertex sets, counted once by their orientation. -/
def crossWeight (w : V → V → ℕ) (S T : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ T, w u v

/-- Interchanging the two sides of a cross weight preserves it for symmetric weights. -/
theorem cross_weight_comm (w : V → V → ℕ) (hsym : ∀ u v, w u v = w v u)
    (S T : Finset V) : crossWeight w S T = crossWeight w T S := by
  unfold crossWeight
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => hsym u v

section Cuts

variable [Fintype V] [DecidableEq V]

/-- Definition 19, where vertices in the set are paired with its complement. -/
def cutWeight (w : V → V → ℕ) (S : Finset V) : ℕ :=
  crossWeight w S Sᶜ

private theorem complement_split {S T : Finset V} (h : Disjoint S T) :
    Sᶜ = T ∪ (S ∪ T)ᶜ := by
  ext u
  simp only [Finset.mem_compl, Finset.mem_union]
  constructor
  · intro hs
    by_cases ht : u ∈ T
    · exact Or.inl ht
    · exact Or.inr fun hmem => hmem.elim hs ht
  · rintro (ht | hout)
    · exact fun hs => Finset.disjoint_left.mp h hs ht
    · exact fun hs => hout (Or.inl hs)

/-- Disjoint cuts share exactly the edges between their two sets, once in each cut. -/
theorem cut_sum_eq_union_add_twice (w : V → V → ℕ) (hsym : ∀ u v, w u v = w v u)
    (S T : Finset V) (h : Disjoint S T) :
    cutWeight w S + cutWeight w T =
      cutWeight w (S ∪ T) + 2 * crossWeight w S T := by
  have hS : Sᶜ = T ∪ (S ∪ T)ᶜ := complement_split h
  have hT : Tᶜ = S ∪ (S ∪ T)ᶜ := by
    simpa only [Finset.union_comm T S] using complement_split h.symm
  have hSo : Disjoint S (S ∪ T)ᶜ := Finset.disjoint_left.mpr fun _ hi ho =>
    (Finset.mem_compl.mp ho) (Finset.mem_union.mpr (Or.inl hi))
  have hTo : Disjoint T (S ∪ T)ᶜ := Finset.disjoint_left.mpr fun _ hi ho =>
    (Finset.mem_compl.mp ho) (Finset.mem_union.mpr (Or.inr hi))
  have hST : crossWeight w S (T ∪ (S ∪ T)ᶜ) =
      crossWeight w S T + crossWeight w S (S ∪ T)ᶜ := by
    simp only [crossWeight, Finset.sum_union hTo, Finset.sum_add_distrib]
  have hTS : crossWeight w T (S ∪ (S ∪ T)ᶜ) =
      crossWeight w T S + crossWeight w T (S ∪ T)ᶜ := by
    simp only [crossWeight, Finset.sum_union hSo, Finset.sum_add_distrib]
  have hU : crossWeight w (S ∪ T) (S ∪ T)ᶜ =
      crossWeight w S (S ∪ T)ᶜ + crossWeight w T (S ∪ T)ᶜ := by
    simp only [crossWeight, Finset.sum_union h]
  unfold cutWeight
  rw [hS, hT, hST, hTS, hU, cross_weight_comm w hsym T S]
  omega

/-- Three cut values recover the disjoint matrix cut of Lemma 21. -/
def threeCuts (query : Finset V → ℕ) (S T : Finset V) : ℕ :=
  (query S + query T - query (S ∪ T)) / 2

/-- The numerator is twice a natural cross weight, so exact division is valid. -/
theorem three_cuts_eq_cross_weight (w : V → V → ℕ) (hsym : ∀ u v, w u v = w v u)
    (S T : Finset V) (h : Disjoint S T) :
    threeCuts (cutWeight w) S T = crossWeight w S T := by
  unfold threeCuts
  rw [cut_sum_eq_union_add_twice w hsym S T h]
  omega

/-- A coherent value query adds the cut value into a register of `bits` bits. -/
def cutOracle (bits : ℕ) (w : V → V → ℕ) :
    Finset V × ZMod (2 ^ bits) ≃ Finset V × ZMod (2 ^ bits) where
  toFun input := (input.1, input.2 + cutWeight w input.1)
  invFun input := (input.1, input.2 - cutWeight w input.1)
  left_inv := by rintro ⟨S, t⟩; simp
  right_inv := by rintro ⟨S, t⟩; simp

/-- A global cut-value bound from a bound on each edge weight. -/
theorem cut_weight_le_size_bound (w : V → V → ℕ) (maxWeight : ℕ)
    (hweight : ∀ u v, w u v ≤ maxWeight) (S : Finset V) :
    cutWeight w S ≤ maxWeight * Fintype.card V ^ 2 := by
  have hrow (u : V) : (∑ v ∈ Sᶜ, w u v) ≤ (Sᶜ).card * maxWeight := by
    calc
      _ ≤ ∑ _ ∈ Sᶜ, maxWeight := Finset.sum_le_sum fun v _ => hweight u v
      _ = _ := by simp
  calc
    cutWeight w S ≤ ∑ _ ∈ S, (Sᶜ).card * maxWeight :=
      Finset.sum_le_sum fun u _ => hrow u
    _ = S.card * ((Sᶜ).card * maxWeight) := by simp
    _ ≤ Fintype.card V * (Fintype.card V * maxWeight) :=
      Nat.mul_le_mul S.card_le_univ (Nat.mul_le_mul_right _ (Sᶜ).card_le_univ)
    _ = _ := by rw [pow_two]; ac_rfl

/-- A sufficient answer width, independently of how many queries the algorithm makes. -/
def answerBits (size maxWeight : ℕ) : ℕ := (maxWeight * size ^ 2).log2 + 1

/-- The size-and-weight answer width fits every cut of the graph. -/
theorem cut_answer_fits (w : V → V → ℕ) (maxWeight : ℕ)
    (hweight : ∀ u v, w u v ≤ maxWeight) (S : Finset V) :
    cutWeight w S < 2 ^ answerBits (Fintype.card V) maxWeight :=
  (cut_weight_le_size_bound w maxWeight hweight S).trans_lt Nat.lt_log2_self

/-- The modular register yields the natural cut value when that value fits the width. -/
theorem cut_oracle_readout (bits : ℕ) (w : V → V → ℕ) (S : Finset V)
    (hfit : cutWeight w S < 2 ^ bits) :
    ((cutOracle bits w (S, 0)).2).val = cutWeight w S := by
  simpa only [cutOracle, Equiv.coe_fn_mk, zero_add] using ZMod.val_natCast_of_lt hfit

/-- Decoding the three finite registers preserves the disjoint cross weight. -/
theorem three_cuts_from_registers (bits : ℕ) (w : V → V → ℕ)
    (hsym : ∀ u v, w u v = w v u) (S T : Finset V) (h : Disjoint S T)
    (hfit : ∀ U, cutWeight w U < 2 ^ bits) :
    threeCuts (fun U => ((cutOracle bits w (U, 0)).2).val) S T = crossWeight w S T := by
  have hdecoded : (fun U => ((cutOracle bits w (U, 0)).2).val) = cutWeight w :=
    funext fun U => cut_oracle_readout bits w U (hfit U)
  rw [hdecoded]
  exact three_cuts_eq_cross_weight w hsym S T h

/-- The three cut instructions for one disjoint cross request. -/
def crossCutInputs (request : Finset V × Finset V) : List (Finset V) :=
  [request.1, request.2, request.1 ∪ request.2]

/-- Decode the three measured values in the order used by the cross-query reduction. -/
def decodeCrossTranscript : List ℕ → Option ℕ
  | [left, right, union] => some ((left + right - union) / 2)
  | _ => none

/-- Execute the cross readout by initializing a fresh answer register for each cut. -/
def runCrossReadout (bits : ℕ) (w : V → V → ℕ)
    (request : Finset V × Finset V) : Option ℕ :=
  decodeCrossTranscript ((crossCutInputs request).map fun U => ((cutOracle bits w (U, 0)).2).val)

/-- Bounded edge weights supply a uniform width for all three calls of an exact cross readout. -/
theorem run_cross_readout (w : V → V → ℕ) (maxWeight : ℕ)
    (hweight : ∀ u v, w u v ≤ maxWeight) (hsym : ∀ u v, w u v = w v u)
    (request : Finset V × Finset V) (hdisjoint : Disjoint request.1 request.2) :
    runCrossReadout (answerBits (Fintype.card V) maxWeight) w request =
      some (crossWeight w request.1 request.2) := by
  simpa only [runCrossReadout, crossCutInputs, List.map_cons, List.map_nil,
    decodeCrossTranscript, threeCuts] using congrArg some
      (three_cuts_from_registers _ w hsym request.1 request.2 hdisjoint
        (cut_answer_fits w maxWeight hweight))

private theorem run_cross_batch (w : V → V → ℕ) (maxWeight : ℕ)
    (hweight : ∀ u v, w u v ≤ maxWeight) (hsym : ∀ u v, w u v = w v u)
    (requests : List (Finset V × Finset V))
    (hdisjoint : ∀ q ∈ requests, Disjoint q.1 q.2) :
    requests.map (runCrossReadout (answerBits (Fintype.card V) maxWeight) w) =
      requests.map (fun q => some (crossWeight w q.1 q.2)) :=
  List.map_congr_left fun q hq => run_cross_readout w maxWeight hweight hsym q (hdisjoint q hq)

/-- The physical cut calls made by a finite batch of cross requests. -/
def cutBatchInputs (requests : List (Finset V × Finset V)) : List (Finset V) :=
  requests.flatMap crossCutInputs

omit [Fintype V] in
/-- Each exact cross readout contributes three cut queries to the batch ledger. -/
theorem cut_batch_length (requests : List (Finset V × Finset V)) :
    (cutBatchInputs requests).length = 3 * requests.length := by
  induction requests with
  | nil => simp [cutBatchInputs]
  | cons request rest ih =>
      change ((crossCutInputs request) ++ cutBatchInputs rest).length = _
      simp only [List.length_append, crossCutInputs, List.length_cons, List.length_nil, ih]
      omega

end Cuts

/-- Successful rounds which at least halve the active count exhaust it within the bit bound. -/
theorem exhausted_after_halving (remaining : ℕ → ℕ) (rounds : ℕ)
    (hhalf : ∀ i, 2 * remaining (i + 1) ≤ remaining i)
    (hsize : remaining 0 < 2 ^ rounds) : remaining rounds = 0 := by
  have hbound (j : ℕ) : 2 ^ j * remaining j ≤ remaining 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
        calc
          2 ^ (j + 1) * remaining (j + 1) =
              2 ^ j * (2 * remaining (j + 1)) := by rw [pow_succ, Nat.mul_assoc]
          _ ≤ 2 ^ j * remaining j := Nat.mul_le_mul_left _ (hhalf j)
          _ ≤ remaining 0 := ih
  by_contra h
  have hpos : 1 ≤ remaining rounds := Nat.one_le_iff_ne_zero.mpr h
  have hle := Nat.mul_le_mul_left (2 ^ rounds) hpos
  rw [Nat.mul_one] at hle
  exact (Nat.not_le_of_lt hsize) (hle.trans (hbound rounds))

/-- Summing the supplied per-round query cap raises the logarithmic exponent by one. -/
theorem query_budget_by_round (rounds logSize stagePower C : ℕ) (cost : Fin rounds → ℕ)
    (hrounds : rounds ≤ logSize) (hcost : ∀ r, cost r ≤ C * logSize ^ stagePower) :
    (∑ r, cost r) ≤ C * logSize ^ (stagePower + 1) := by
  calc
    _ ≤ ∑ _ : Fin rounds, C * logSize ^ stagePower := Finset.sum_le_sum fun i _ => hcost i
    _ = rounds * (C * logSize ^ stagePower) := by simp
    _ ≤ logSize * (C * logSize ^ stagePower) := Nat.mul_le_mul_right _ hrounds
    _ = _ := by rw [pow_succ]; ac_rfl

/-- With the degree parameter of Theorem 44, the component stages have a sixth-power
total query cap. The two terms of the per-stage estimate from Lemma 43 are supplied. -/
theorem component_query_budget (rounds logSize C D : ℕ) (cost : Fin rounds → ℕ)
    (hrounds : rounds ≤ logSize)
    (hcost : ∀ r, cost r ≤ C * logSize ^ 5 + D * (1024 * logSize ^ 2) * logSize ^ 3) :
    (∑ r, cost r) ≤ (C + 1024 * D) * logSize ^ 6 := by
  apply query_budget_by_round rounds logSize 5 (C + 1024 * D) cost hrounds
  intro r
  calc
    _ ≤ C * logSize ^ 5 + D * (1024 * logSize ^ 2) * logSize ^ 3 := hcost r
    _ = _ := by ring

/-- Exact responses and the cut-query budget for the same finite component-stage
schedule. The request-length caps are hypotheses about the supplied stages. -/
theorem component_cross_readout_budget [Fintype V] [DecidableEq V] (w : V → V → ℕ)
    (maxWeight : ℕ) (hweight : ∀ u v, w u v ≤ maxWeight) (hsym : ∀ u v, w u v = w v u)
    (rounds logSize C D : ℕ) (requests : Fin rounds → List (Finset V × Finset V))
    (hdisjoint : ∀ r q, q ∈ requests r → Disjoint q.1 q.2)
    (hrounds : rounds ≤ logSize)
    (hcost : ∀ r, (requests r).length ≤ C * logSize ^ 5 + D * (1024 * logSize ^ 2) * logSize ^ 3) :
    (∀ r, (requests r).map (runCrossReadout (answerBits (Fintype.card V) maxWeight) w) =
      (requests r).map (fun q => some (crossWeight w q.1 q.2))) ∧
    (∑ r, (cutBatchInputs (requests r)).length) ≤ 3 * ((C + 1024 * D) * logSize ^ 6) := by
  constructor
  · exact fun r => run_cross_batch w maxWeight hweight hsym (requests r) (hdisjoint r)
  · simp only [cut_batch_length, ← Finset.mul_sum]
    exact Nat.mul_le_mul_left 3
      (component_query_budget rounds logSize C D (fun r => (requests r).length) hrounds hcost)

/-- With the degree parameter of Theorem 51, the witness stages have an eighth-power
total query cap. The two terms of the per-stage estimate from Lemma 50 are supplied. -/
theorem forest_query_budget (rounds logSize C D : ℕ) (cost : Fin rounds → ℕ)
    (hrounds : rounds ≤ logSize)
    (hcost : ∀ r, cost r ≤ C * (1024 * logSize ^ 2) * logSize ^ 5 +
      D * (1024 * logSize ^ 2) ^ 2 * logSize ^ 3) :
    (∑ r, cost r) ≤ (1024 * C + 1024 ^ 2 * D) * logSize ^ 8 := by
  apply query_budget_by_round rounds logSize 7 (1024 * C + 1024 ^ 2 * D) cost hrounds
  intro r
  calc
    _ ≤ C * (1024 * logSize ^ 2) * logSize ^ 5 +
        D * (1024 * logSize ^ 2) ^ 2 * logSize ^ 3 := hcost r
    _ = _ := by ring

/-- Exact weighted cross responses and the total measured cut cost for the same
supplied witness-stage schedule of Theorem 51. -/
theorem forest_cross_readout_budget [Fintype V] [DecidableEq V] (w : V → V → ℕ)
    (maxWeight : ℕ) (hweight : ∀ u v, w u v ≤ maxWeight) (hsym : ∀ u v, w u v = w v u)
    (rounds logSize C D : ℕ) (requests : Fin rounds → List (Finset V × Finset V))
    (hdisjoint : ∀ r q, q ∈ requests r → Disjoint q.1 q.2)
    (hrounds : rounds ≤ logSize)
    (hcost : ∀ r, (requests r).length ≤ C * (1024 * logSize ^ 2) * logSize ^ 5 +
      D * (1024 * logSize ^ 2) ^ 2 * logSize ^ 3) :
    (∀ r, (requests r).map (runCrossReadout (answerBits (Fintype.card V) maxWeight) w) =
      (requests r).map (fun q => some (crossWeight w q.1 q.2))) ∧
    (∑ r, (cutBatchInputs (requests r)).length) ≤
      3 * ((1024 * C + 1024 ^ 2 * D) * logSize ^ 8) := by
  constructor
  · exact fun r => run_cross_batch w maxWeight hweight hsym (requests r) (hdisjoint r)
  · simp only [cut_batch_length, ← Finset.mul_sum]
    exact Nat.mul_le_mul_left 3
      (forest_query_budget rounds logSize C D (fun r => (requests r).length) hrounds hcost)

end Qatlib.Papers.GraphCut20
