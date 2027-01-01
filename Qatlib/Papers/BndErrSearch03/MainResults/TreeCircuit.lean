/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.CompileQuery
public import Qatlib.Papers.BndErrSearch03.MainResults.Substitution

@[expose] public section

/-!
# Measured algorithms on Boolean input variables

We represent a tree evaluator by a single family of unitaries on a
fixed finite register. The base case in [HoyerMoscaDeWolf2003, p. 8]
reads one variable exactly. The whole evaluator can be converted to
the paper's standard query convention with clean scratch.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath

variable {L I : Type}

/-- A measured Boolean circuit whose input dependence is limited to the
specified routed layers. All other data, including the readout, are fixed. -/
structure Evaluator (L : Type) where
  /-- The full finite record in the computational basis. -/
  Record : Type
  /-- Finiteness of the record. -/
  [finite : Fintype Record]
  /-- Equality of record labels is decidable. -/
  [equal : DecidableEq Record]
  /-- Initial record label. -/
  seed : Record
  /-- Gate family, defined on the full register. -/
  run : (L → Bool) → Gate Record
  /-- Classically read output bit. -/
  read : Record → Bool
  /-- Number of routed layers. -/
  cost : ℕ
  /-- Derivation of the actual operator by input-independent gates and routed layers. -/
  routes : Routes cost run

attribute [instance] Evaluator.finite Evaluator.equal

namespace Evaluator

variable (P : Evaluator L)

/-- Probability of an event depending on the output bit. -/
def prob (x : L → Bool) (b : Bool → Bool) : ℝ :=
  mass (fun r => P.run x r P.seed) (fun r => b (P.read r))

/-- The probability of an incorrect output is at most one tenth on every input. -/
def computes (f : (L → Bool) → Bool) : Prop :=
  ∀ x, P.prob x (fun b => decide (b ≠ f x)) ≤ 1 / 10

/-- Reading a single Boolean variable exactly requires one routed layer. -/
def leaf (i : L) : Evaluator L :=
  let B : Layer L Bool := ⟨fun _ => i, Bool.not, fun b => by simp, fun _ => rfl⟩
  ⟨Bool, false, B.gate, id, 1, Routes.single B⟩

/-- The leaf algorithm has zero failure probability for both values of the input. -/
theorem leaf_exact (i : L) (x : L → Bool) :
    (leaf i).prob x (fun b => decide (b ≠ x i)) = 0 := by
  change (∑ b : Bool, if decide (b ≠ x i) then
    ‖(leaf i).run x b false‖ ^ 2 else 0) = 0
  rw [Fintype.sum_bool]
  cases h : x i <;> simp [leaf, Layer.gate, Layer.act, permMatrix, h]

variable [Fintype L] [DecidableEq L]

/-- One compiled standard-query word realizes every measured output event
on every input. Only a single clean address-response pair is added. -/
theorem standard (i₀ : L) :
    ∃ D, Queries L P.Record (2 * P.cost) D ∧ ∀ x b,
      mass (fun r => D x r (P.seed,i₀,false)) (fun r => b (P.read r.1)) = P.prob x b := by
  obtain ⟨D, hq, hc⟩ := P.routes.compile i₀
  exact ⟨D, hq, fun x b => (hc x).measure P.seed (fun r => b (P.read r))⟩

end Evaluator

end Qatlib.Papers.BndErrSearch03.MainResults.Search
