/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SingleQudit14.MainResults.OrientationCircuit
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveInfo.ClassicalDefs
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Classical cost of distinguishing the two cyclic orientations

The test uses adjacent inputs. One query is insufficient even for bounded
error with a finite random seed. Under a uniform shift the answer at any
fixed address is uniform for either orientation. The two-query algorithm
and the Fourier word use the same promise as arXiv:1403.5861v3, Equation (7).
-/

set_option autoImplicit false

namespace Qatlib.Papers.SingleQudit14.MainResults

open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QuditTeleport.TeleportCore

variable {d : ℕ} [NeZero d]

/-- Read `f(x)` and `f(x+1)`, then check whether their difference is one. -/
def adjacentTest (x : ZMod d) : QueryTree (ZMod d) (ZMod d) Bool :=
  .ask x fun a => .ask (x + 1) fun b => .leaf (decide (b - a = 1))

/-- The adjacent test uses exactly two evaluations and is correct under the
orientation promise. The inequality `d ≥ 3` distinguishes the two differences. -/
theorem adjacent_test_run (hd : 3 ≤ d) (x : ZMod d) (f : Equiv.Perm (ZMod d)) :
    (run f (adjacentTest x)).2 = 2 ∧
      (IsPositiveCyclic f → (run f (adjacentTest x)).1 = true) ∧
      (IsNegativeCyclic f → (run f (adjacentTest x)).1 = false) := by
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨s, rfl⟩
    have h : x + 1 + s - (x + s) = 1 := by abel
    simp [adjacentTest, run, h]
  · rintro ⟨c, rfl⟩
    have h : c - (x + 1) - (c - x) = -1 := by abel
    simp [adjacentTest, run, h, (one_ne_neg_one hd).symm]

/-- In the common deterministic query-tree model any exact solution needs
two evaluations on at least one promised input. -/
theorem exact_orientation_lower (hd : 3 ≤ d) (t : QueryTree (ZMod d) (ZMod d) Bool)
    (hp : ∀ s, (run (rotPerm s) t).1 = true)
    (hn : ∀ c, (run (reflPerm c) t).1 = false) :
    ∃ f : Equiv.Perm (ZMod d), (IsPositiveCyclic f ∨ IsNegativeCyclic f) ∧ 2 ≤ (run f t).2 := by
  by_contra! h
  cases t with
  | leaf b =>
    have h1 : b = true := hp 0
    have h2 : b = false := hn 0
    simp [h1] at h2
  | ask x next =>
    have agree (f : Equiv.Perm (ZMod d)) (hf : IsPositiveCyclic f ∨ IsNegativeCyclic f) :
        (run (fun _ => 0) (next (f x))).1 = (run f (.ask x next)).1 := by
      have hlt := h f hf
      simp only [run] at hlt ⊢
      cases ht : next (f x) with
      | leaf _ => rfl
      | ask y more =>
        rw [ht, run] at hlt
        omega
    apply classical_one_query_insufficient hd
    refine ⟨fun _ a => (run (fun _ => 0) (next a)).1, x, ?_, ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact (agree _ (Or.inl ⟨s, rfl⟩)).trans (hp s)
    · rintro _ ⟨c, rfl⟩
      exact (agree _ (Or.inr ⟨c, rfl⟩)).trans (hn c)

/-- Exact one-versus-two separation. Both procedures receive the forward
permutation. The cost counts calls to that permutation. -/
theorem one_versus_two (hd : 3 ≤ d) (f : Equiv.Perm (ZMod d))
    (hf : IsPositiveCyclic f ∨ IsNegativeCyclic f) :
    QueryCount (orientationCircuit d) = 1 ∧ (run f (adjacentTest 0)).2 = 2 ∧
      BornProb (Run (permMatrix f) (orientationCircuit d) (Ket 1)) 1 =
        if (run f (adjacentTest 0)).1 then 1 else 0 := by
  have hc := adjacent_test_run hd 0 f
  refine ⟨(orientation_circuit_cost d).2.1, hc.1, ?_⟩
  rcases hf with hp | hn
  · rw [hc.2.1 hp, (orientation_readout f 1 1).1 hp]
    simp
  · rw [hc.2.2 hn, (orientation_readout f 1 1).2 hn]
    simp [one_ne_neg_one hd]

/-- On a balanced pair of uniform shifts, a single classical evaluation
has exactly half success for any decision rule. -/
theorem single_query_balance (x : ZMod d) (verdict : ZMod d → Bool) :
    (∑ s : ZMod d, (if verdict (rotPerm s x) then (1 : ℝ) else 0)) +
      (∑ c : ZMod d, (if verdict (reflPerm c x) then (0 : ℝ) else 1)) = d := by
  have hp := Equiv.sum_comp (Equiv.addLeft x) (fun y => if verdict y then (1 : ℝ) else 0)
  have hn := Equiv.sum_comp (Equiv.subRight x) (fun y => if verdict y then (0 : ℝ) else 1)
  refine (congrArg₂ (· + ·) hp hn).trans ?_
  rw [← Finset.sum_add_distrib]
  have h (y : ZMod d) :
      (if verdict y then (1 : ℝ) else 0) + (if verdict y then 0 else 1) = 1 := by
    split <;> simp
  simp [h, ZMod.card]

/-- A finite random seed can choose both the address and the postprocessing.
There is still a promised input on which the success probability is at most half. -/
theorem randomized_single_query_limit {S : Type} [Fintype S] (weight : S → ℝ)
    (x : S → ZMod d) (verdict : S → ZMod d → Bool) (hmass : ∑ s, weight s = 1)
    (_hw : ∀ s, 0 ≤ weight s) :
    ∃ a : ZMod d,
      (∑ s, weight s * (if verdict s (rotPerm a (x s)) then (1 : ℝ) else 0)) ≤ 1 / 2 ∨
      (∑ s, weight s * (if verdict s (reflPerm a (x s)) then (0 : ℝ) else 1)) ≤ 1 / 2 := by
  by_contra! h
  have hlt : (∑ _a : ZMod d, (1 : ℝ)) <
      ∑ a : ZMod d, ((∑ s, weight s * (if verdict s (rotPerm a (x s)) then (1 : ℝ) else 0)) +
        ∑ s, weight s * (if verdict s (reflPerm a (x s)) then (0 : ℝ) else 1)) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro a _
    linarith [(h a).1, (h a).2]
  simp only [← Finset.sum_add_distrib, ← mul_add] at hlt
  rw [Finset.sum_comm] at hlt
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, single_query_balance] at hlt
  rw [← Finset.sum_mul, hmass, one_mul] at hlt
  simp [ZMod.card] at hlt

end Qatlib.Papers.SingleQudit14.MainResults
