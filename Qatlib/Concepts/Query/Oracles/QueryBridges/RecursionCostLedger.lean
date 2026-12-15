/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.GateArtifacts.CleanReset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Cost of nested reversible calls

A trial executes a reversible computation, copies its output, runs the inverse,
and checks the output. The computation and its inverse have equal modeled cost.
Each makes a fixed number of serial child calls. The parent workspace stays live
while a child is active. Child and verifier scratch are reused across trials.
Independent repetitions with verifiable success use the all-fail probability.
The recurrence accounts for a supplied implementation and a per-trial error
certificate. Verifier costs and retained output registers belong to the caller.
-/

namespace Qatlib.Concepts.QueryBridges.RecursionCostLedger

open scoped BigOperators
open Qatlib.Concepts.GateArtifacts.CleanReset
  (CompReg ComputesClean bennett bennett_apply wordPerm wordPerm_append)

/-- Two reversible words composed in execution order give a clean answer oracle when their
combined computation meets the reset contract. -/
theorem staged_clean_oracle {A Anc : Type*} (first second : List (Equiv.Perm (CompReg A Anc)))
    (f : A → Bool) (reset : Anc)
    (h : ComputesClean ((wordPerm first).trans (wordPerm second)) f reset)
    (x : A) (answer : Bool) :
    bennett (wordPerm (first ++ second)) ((x, answer), (false, reset)) =
      ((x, answer ^^ f x), (false, reset)) := by
  rw [wordPerm_append]
  exact bennett_apply h x answer

/-- Elapsed time, primitive queries, and peak auxiliary qubits on a fixed schedule. -/
structure Cost where
  time : ℕ
  queries : ℕ
  ancillas : ℕ

/-- One level reserves parent scratch, uses serial child calls, and repeats the full trial. -/
structure Layer where
  localCost : Cost
  childCalls : ℕ
  copyTime : ℕ
  verifierTime : ℕ
  verifierAncillas : ℕ
  extraTrials : ℕ

/-- Count the initial trial and all scheduled repetitions. -/
def Layer.trials (level : Layer) : ℕ :=
  level.extraTrials + 1

/-- Count both forward and inverse invocations of the child within one trial. -/
def Layer.trialChildCalls (level : Layer) : ℕ :=
  2 * level.childCalls

/-- Count child invocations in the entire repeated schedule. -/
def Layer.childFactor (level : Layer) : ℕ :=
  level.trials * level.trialChildCalls

/-- Charge the parent computation, inverse, copy, and verification at each trial. -/
def Layer.timeOverhead (level : Layer) : ℕ :=
  level.trials * (2 * level.localCost.time + level.copyTime + level.verifierTime)

/-- Charge the parent queries in the forward and inverse computations at each trial. -/
def Layer.queryOverhead (level : Layer) : ℕ :=
  level.trials * (2 * level.localCost.queries)

/-- Charge a level at fixed child cost. Verification and the child use disjoint phases. -/
def layerCost (level : Layer) (child : Cost) : Cost :=
  ⟨level.timeOverhead + level.childFactor * child.time,
    level.queryOverhead + level.childFactor * child.queries,
    level.localCost.ancillas + max
      (if level.childCalls = 0 then 0 else child.ancillas) level.verifierAncillas⟩

/-- The affine time and query charges equal running the stated trial schedule. -/
theorem layer_cost_eq_trials (level : Layer) (child : Cost) :
    (layerCost level child).time =
      level.trials * (2 * (level.localCost.time + level.childCalls * child.time) +
        level.copyTime + level.verifierTime) ∧
    (layerCost level child).queries =
      level.trials * (2 * (level.localCost.queries + level.childCalls * child.queries)) := by
  constructor <;>
    simp only [layerCost, Layer.timeOverhead, Layer.queryOverhead, Layer.childFactor,
      Layer.trialChildCalls] <;> ring

/-- Fold a stack of nested levels, outermost first, over the base implementation cost. -/
def recursiveCost : List Layer → Cost → Cost
  | [], leaf => leaf
  | level :: inner, leaf => layerCost level (recursiveCost inner leaf)

/-- At depth two, products of the invocation factors multiply both the inner and leaf charges. -/
theorem depth_two_cost (outer inner : Layer) (leaf : Cost) :
    (recursiveCost [outer, inner] leaf).time =
      outer.timeOverhead + outer.childFactor * inner.timeOverhead +
        outer.childFactor * inner.childFactor * leaf.time ∧
    (recursiveCost [outer, inner] leaf).queries =
      outer.queryOverhead + outer.childFactor * inner.queryOverhead +
        outer.childFactor * inner.childFactor * leaf.queries := by
  constructor <;> simp only [recursiveCost, layerCost] <;> ring

/-- The two-level scratch peak nests reservations when each calling level has a child phase. -/
theorem depth_two_ancillas (outer inner : Layer) (leaf : Cost)
    (ho : outer.childCalls ≠ 0) (hi : inner.childCalls ≠ 0) :
    (recursiveCost [outer, inner] leaf).ancillas =
      outer.localCost.ancillas + max
        (inner.localCost.ancillas + max leaf.ancillas inner.verifierAncillas)
        outer.verifierAncillas := by
  simp [recursiveCost, layerCost, ho, hi]

/-- The scalar majorant adds a fixed overhead and multiplies the nested cost at each level. -/
def affineBound (overhead factor leaf : ℕ) : ℕ → ℕ
  | 0 => leaf
  | depth + 1 => overhead + factor * affineBound overhead factor leaf depth

/-- The uniform affine majorant has a geometric sum of overheads and a scaled leaf charge. -/
theorem affine_bound_closed (overhead factor leaf depth : ℕ) :
    affineBound overhead factor leaf depth =
      (∑ i ∈ Finset.range depth, factor ^ i) * overhead + factor ^ depth * leaf := by
  induction depth with
  | zero => simp [affineBound]
  | succ depth ih =>
    rw [affineBound, ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ, ← Finset.sum_mul]
    ring

/-- Each scheduled scratch peak is at most the sum of the parent, child, and verifier reservations. -/
theorem layer_ancillas_le (level : Layer) (child : Cost) :
    (layerCost level child).ancillas ≤
      level.localCost.ancillas + level.verifierAncillas + child.ancillas := by
  simp only [layerCost]
  split <;> omega

/-- Uniform per-level bounds give geometric time and query majorants and a linear scratch bound. -/
theorem recursive_cost_le (levels : List Layer) (leaf : Cost)
    (timeCap queryCap scratchCap factor : ℕ)
    (hl : ∀ level ∈ levels,
      level.timeOverhead ≤ timeCap ∧ level.queryOverhead ≤ queryCap ∧
        level.localCost.ancillas + level.verifierAncillas ≤ scratchCap ∧
        level.childFactor ≤ factor) :
    (recursiveCost levels leaf).time ≤ affineBound timeCap factor leaf.time levels.length ∧
    (recursiveCost levels leaf).queries ≤ affineBound queryCap factor leaf.queries levels.length ∧
    (recursiveCost levels leaf).ancillas ≤ levels.length * scratchCap + leaf.ancillas := by
  induction levels with
  | nil => simp [recursiveCost, affineBound]
  | cons level levels ih =>
    obtain ⟨hTime, hQuery, hScratch, hFactor⟩ := hl level (List.mem_cons_self ..)
    obtain ⟨ihTime, ihQuery, ihScratch⟩ :=
      ih (fun item hm => hl item (List.mem_cons_of_mem _ hm))
    refine ⟨?_, ?_, ?_⟩
    · exact Nat.add_le_add hTime (Nat.mul_le_mul hFactor ihTime)
    · exact Nat.add_le_add hQuery (Nat.mul_le_mul hFactor ihQuery)
    · rw [recursiveCost, List.length_cons, Nat.succ_mul]
      have h := layer_ancillas_le level (recursiveCost levels leaf)
      omega

/-- With verifiable successes, independent fixed repetitions fail only when all trials fail. -/
noncomputable def failureStep (level : Layer) (localFailure childFailure : ℝ) : ℝ :=
  min 1 (localFailure + (level.trialChildCalls : ℝ) * childFailure) ^ level.trials

/-- Single-trial union bounds and independence give the stated product failure bound. -/
theorem independent_failures_le (level : Layer) (localFailure childFailure : ℝ)
    (trialMass : Fin level.trials → ℝ) (h0 : ∀ i, 0 ≤ trialMass i) (h1 : ∀ i, trialMass i ≤ 1)
    (h : ∀ i, trialMass i ≤ localFailure + (level.trialChildCalls : ℝ) * childFailure) :
    (∏ i, trialMass i) ≤ failureStep level localFailure childFailure := by
  calc
    _ ≤ ∏ _i : Fin level.trials, min 1 (localFailure + (level.trialChildCalls : ℝ) * childFailure) :=
      Finset.prod_le_prod₀ (fun i _ => h0 i) (fun i _ => le_min (h1 i) (h i))
    _ = _ := by simp [failureStep]

/-- A nonnegative child budget produces a nonnegative amplified budget. -/
theorem failure_step_nonneg (level : Layer) {localFailure childFailure : ℝ}
    (hl : 0 ≤ localFailure) (hc : 0 ≤ childFailure) :
    0 ≤ failureStep level localFailure childFailure :=
  pow_nonneg (le_min zero_le_one (add_nonneg hl (mul_nonneg (Nat.cast_nonneg _) hc))) _

/-- Increasing a nonnegative child budget can only increase the amplified budget. -/
theorem failure_step_mono (level : Layer) {localFailure p q : ℝ}
    (hl : 0 ≤ localFailure) (hp : 0 ≤ p) (hpq : p ≤ q) :
    failureStep level localFailure p ≤ failureStep level localFailure q := by
  unfold failureStep
  apply pow_le_pow_left₀ (le_min zero_le_one (add_nonneg hl (mul_nonneg (Nat.cast_nonneg _) hp)))
  exact min_le_min_left 1 (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpq (Nat.cast_nonneg _)))

/-- Propagate one-trial local error budgets through all levels of the stack. -/
noncomputable def recursiveFailure : List (Layer × ℝ) → ℝ → ℝ
  | [], leaf => leaf
  | (level, localFailure) :: levels, leaf =>
    failureStep level localFailure (recursiveFailure levels leaf)

/-- Nonnegative local and leaf budgets give a nonnegative recursive bound. -/
theorem recursive_failure_nonneg (levels : List (Layer × ℝ)) {leaf : ℝ}
    (hLeaf : 0 ≤ leaf) (hLocal : ∀ item ∈ levels, 0 ≤ item.2) :
    0 ≤ recursiveFailure levels leaf := by
  induction levels with
  | nil => exact hLeaf
  | cons item levels ih =>
    exact failure_step_nonneg item.1 (hLocal item (List.mem_cons_self ..))
      (ih (fun level hm => hLocal level (List.mem_cons_of_mem _ hm)))

/-- The finite-depth failure recurrence transports any valid upper bound on the leaf error. -/
theorem recursive_failure_mono (levels : List (Layer × ℝ)) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hLocal : ∀ item ∈ levels, 0 ≤ item.2) :
    recursiveFailure levels p ≤ recursiveFailure levels q := by
  induction levels with
  | nil => exact hpq
  | cons item levels ih =>
    have hInner : ∀ level ∈ levels, 0 ≤ (level : Layer × ℝ).2 :=
      fun level hm => hLocal level (List.mem_cons_of_mem _ hm)
    exact failure_step_mono item.1 (hLocal item (List.mem_cons_self ..))
      (recursive_failure_nonneg levels hp hInner) (ih hInner)

end Qatlib.Concepts.QueryBridges.RecursionCostLedger
