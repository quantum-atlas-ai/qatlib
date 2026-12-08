/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Query costs for two-level walk plans

A setup produces the first database, an update replaces that database, and a check uses it
without replacing it. A plan can choose its continuation from a checking result. Uniform
bounds on every continuation give a bound on the executed path. The outer check can run a
complete inner plan with either a charged initializer or a database already held by the
outer walk. The step bounds are supplied by the application.
-/

namespace Qatlib.Concepts.WalkSearch.NestedWalkCost

/-- An operation's value and the number of queries it charges. -/
structure Charged (α : Type*) where
  value : α
  queries : ℕ

/-- Execute the next operation on the first result and charge both operations. -/
def Charged.thenDo {α β : Type*} (first : Charged α) (next : α → Charged β) : Charged β :=
  let second := next first.value
  ⟨second.value, first.queries + second.queries⟩

/-- Database setup, update, and read-only checking operations. -/
structure Walk (Input DB Move Key Answer : Type*) where
  setup : Input → Charged DB
  update : DB → Move → Charged DB
  check : DB → Key → Charged Answer

/-- Uniform query caps for the three phases. -/
structure Caps where
  setup : ℕ
  update : ℕ
  check : ℕ

variable {Input DB Move Key Answer Result : Type*}

/-- Each cap applies to every input of its associated operation. -/
def Walk.Respects (walk : Walk Input DB Move Key Answer) (cap : Caps) : Prop :=
  (∀ input, (walk.setup input).queries ≤ cap.setup) ∧
  (∀ db move, (walk.update db move).queries ≤ cap.update) ∧
  (∀ db key, (walk.check db key).queries ≤ cap.check)

/-- A database walk plan with a pure final read and answer-dependent continuations. -/
inductive Plan (DB Move Key Answer Result : Type*) where
  | finish (read : DB → Result)
  | update (move : Move) (next : Plan DB Move Key Answer Result)
  | check (key : Key) (next : Answer → Plan DB Move Key Answer Result)

/-- Every branch of the plan fits the given update and check counts. -/
inductive Plan.Within : Plan DB Move Key Answer Result → ℕ → ℕ → Prop where
  | finish (read : DB → Result) (u c : ℕ) : Within (.finish read) u c
  | update {next u c} (move : Move) :
      Within next u c → Within (.update move next) (u + 1) c
  | check {next u c} (key : Key) :
      (∀ answer, Within (next answer) u c) → Within (.check key next) u (c + 1)

/-- Run a plan from a database. The check continuation uses the same outer database. -/
def Plan.run (walk : Walk Input DB Move Key Answer) :
    Plan DB Move Key Answer Result → DB → Charged Result
  | .finish read, db => ⟨read db, 0⟩
  | .update move next, db => (walk.update db move).thenDo (next.run walk)
  | .check key next, db => (walk.check db key).thenDo fun answer => (next answer).run walk db

/-- Acquire the starting database and execute the supplied plan. -/
def Plan.runFrom (plan : Plan DB Move Key Answer Result) (walk : Walk Input DB Move Key Answer)
    (initial : Charged DB) : Charged Result :=
  initial.thenDo (plan.run walk)

/-- Charge the setup operation on the external input and execute the plan. -/
def Plan.execute (plan : Plan DB Move Key Answer Result) (walk : Walk Input DB Move Key Answer)
    (input : Input) : Charged Result :=
  plan.runFrom walk (walk.setup input)

/-- Bounds on all continuations are sufficient to bound the queries of the realized path. -/
theorem Plan.run_queries_le (walk : Walk Input DB Move Key Answer)
    (updateCap checkCap : ℕ)
    (hu : ∀ db move, (walk.update db move).queries ≤ updateCap)
    (hc : ∀ db key, (walk.check db key).queries ≤ checkCap)
    {plan : Plan DB Move Key Answer Result} {u c : ℕ} (h : plan.Within u c) (db : DB) :
    (plan.run walk db).queries ≤ u * updateCap + c * checkCap := by
  induction h generalizing db with
  | finish => exact Nat.zero_le _
  | @update next u c move _ ih =>
    calc
      _ ≤ updateCap + (u * updateCap + c * checkCap) := Nat.add_le_add (hu db move) (ih _)
      _ = _ := by ring
  | @check next u c key _ ih =>
    calc
      _ ≤ checkCap + (u * updateCap + c * checkCap) :=
        Nat.add_le_add (hc db key) (ih (walk.check db key).value db)
      _ = _ := by ring

/-- An initialization charge is paid once for a plan, in addition to its update and check costs. -/
theorem Plan.run_from_queries_le (walk : Walk Input DB Move Key Answer)
    (cap : Caps) (hw : walk.Respects cap) {plan : Plan DB Move Key Answer Result}
    {u c : ℕ} (h : plan.Within u c) (initial : Charged DB) :
    (plan.runFrom walk initial).queries ≤ initial.queries + (u * cap.update + c * cap.check) :=
  Nat.add_le_add_left (Plan.run_queries_le walk _ _ hw.2.1 hw.2.2 h initial.value) _

/-- The setup, update, and check contract gives a single-layer query bound. -/
theorem Plan.execute_queries_le (walk : Walk Input DB Move Key Answer)
    (cap : Caps) (hw : walk.Respects cap) {plan : Plan DB Move Key Answer Result}
    {u c : ℕ} (h : plan.Within u c) (input : Input) :
    (plan.execute walk input).queries ≤ cap.setup + (u * cap.update + c * cap.check) :=
  (Plan.run_from_queries_le walk cap hw h (walk.setup input)).trans
    (Nat.add_le_add_right (hw.1 input) _)

section Nested

variable {InnerInput InnerDB InnerMove InnerKey InnerAnswer : Type*}

/-- Replace the outer checking operation by an inner plan selected from the current database
and check key. The initializer determines whether this invocation acquires a new inner
database or uses one supplied by the outer state. -/
def Walk.nestCheck (outer : Walk Input DB Move Key Answer)
    (inner : Walk InnerInput InnerDB InnerMove InnerKey InnerAnswer)
    (getInitial : DB → Key → Charged InnerDB)
    (plan : DB → Key → Plan InnerDB InnerMove InnerKey InnerAnswer Answer) :
    Walk Input DB Move Key Answer :=
  { outer with check := fun db key => (plan db key).runFrom inner (getInitial db key) }

/-- A bound on the inner initialization charge and phase counts becomes a bound on each
outer check. The outer setup and update retain their original caps. -/
theorem Walk.nest_check_respects (outer : Walk Input DB Move Key Answer)
    (inner : Walk InnerInput InnerDB InnerMove InnerKey InnerAnswer)
    (getInitial : DB → Key → Charged InnerDB)
    (plan : DB → Key → Plan InnerDB InnerMove InnerKey InnerAnswer Answer)
    (outerCap innerCap : Caps) (ho : outer.Respects outerCap) (hi : inner.Respects innerCap)
    {initialCap innerUpdates innerChecks : ℕ}
    (hinit : ∀ db key, (getInitial db key).queries ≤ initialCap)
    (hplan : ∀ db key, (plan db key).Within innerUpdates innerChecks) :
    (outer.nestCheck inner getInitial plan).Respects
      ⟨outerCap.setup, outerCap.update,
        initialCap + (innerUpdates * innerCap.update + innerChecks * innerCap.check)⟩ := by
  refine ⟨ho.1, ho.2.1, fun db key => ?_⟩
  exact (Plan.run_from_queries_le inner innerCap hi (hplan db key) (getInitial db key)).trans
    (Nat.add_le_add_right (hinit db key) _)

/-- In a two-level plan, each outer check contributes up to one inner initialization
and the products of the outer check count with the inner phase counts. -/
theorem Plan.nested_queries_le (outer : Walk Input DB Move Key Answer)
    (inner : Walk InnerInput InnerDB InnerMove InnerKey InnerAnswer)
    (getInitial : DB → Key → Charged InnerDB)
    (plan : DB → Key → Plan InnerDB InnerMove InnerKey InnerAnswer Answer)
    (outerCap innerCap : Caps) (ho : outer.Respects outerCap) (hi : inner.Respects innerCap)
    {initialCap innerUpdates innerChecks outerUpdates outerChecks : ℕ}
    (hinit : ∀ db key, (getInitial db key).queries ≤ initialCap)
    (hplan : ∀ db key, (plan db key).Within innerUpdates innerChecks)
    {outerPlan : Plan DB Move Key Answer Result} (houter : outerPlan.Within outerUpdates outerChecks)
    (input : Input) :
    (outerPlan.execute (outer.nestCheck inner getInitial plan) input).queries ≤
      outerCap.setup + outerUpdates * outerCap.update + outerChecks * initialCap +
        (outerChecks * innerUpdates) * innerCap.update +
        (outerChecks * innerChecks) * innerCap.check := by
  refine (Plan.execute_queries_le _ _ (Walk.nest_check_respects outer inner getInitial plan
    outerCap innerCap ho hi hinit hplan) houter input).trans_eq ?_
  change outerCap.setup + (outerUpdates * outerCap.update +
    outerChecks * (initialCap + (innerUpdates * innerCap.update + innerChecks * innerCap.check))) = _
  ring

/-- A plan which reads pre-initialized inner data from the outer database pays no
per-check initialization charge. The outer contract is responsible for maintaining it. -/
theorem Plan.nested_cached_queries_le (outer : Walk Input DB Move Key Answer)
    (inner : Walk InnerInput InnerDB InnerMove InnerKey InnerAnswer)
    (stored : DB → Key → InnerDB)
    (plan : DB → Key → Plan InnerDB InnerMove InnerKey InnerAnswer Answer)
    (outerCap innerCap : Caps) (ho : outer.Respects outerCap) (hi : inner.Respects innerCap)
    {innerUpdates innerChecks outerUpdates outerChecks : ℕ}
    (hplan : ∀ db key, (plan db key).Within innerUpdates innerChecks)
    {outerPlan : Plan DB Move Key Answer Result} (houter : outerPlan.Within outerUpdates outerChecks)
    (input : Input) :
    (outerPlan.execute (outer.nestCheck inner (fun db key => ⟨stored db key, 0⟩) plan) input).queries ≤
      outerCap.setup + outerUpdates * outerCap.update +
        (outerChecks * innerUpdates) * innerCap.update +
        (outerChecks * innerChecks) * innerCap.check := by
  simpa only [Nat.mul_zero, Nat.add_zero] using
    Plan.nested_queries_le outer inner (fun db key => ⟨stored db key, 0⟩) plan
      outerCap innerCap ho hi (fun _ _ => Nat.le_refl 0) hplan houter input

end Nested

end Qatlib.Concepts.WalkSearch.NestedWalkCost
