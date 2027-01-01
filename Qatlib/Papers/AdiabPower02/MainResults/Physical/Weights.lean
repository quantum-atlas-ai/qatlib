/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Transcript
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One evaluation per Hamming layer for a permutation invariant cost

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
variable {n : ℕ}

namespace Queries

variable {β : Type}

/-- The canonical assignment with exactly the first k variables set. -/
def prefixSet (k : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.map (Fin.castLEEmb (Nat.le_of_lt_succ k.isLt))

/-- The representatives cover the required weights, including zero and n. -/
theorem weight_prefix (k : Fin (n + 1)) : (prefixSet k).card = k.val := by
  simp [prefixSet]

/-- One representative of each weight, paired with its single evaluation. -/
def byWeight (f : Finset (Fin n) → β) : List (Finset (Fin n) × β) :=
  (List.finRange (n + 1)).map fun k => (prefixSet k, f (prefixSet k))

/-- Exactly n+1 entries are queried. This count also holds for n = 0. -/
theorem weight_count (f : Finset (Fin n) → β) : (byWeight f).length = n + 1 := by
  simp [byWeight]

/-- Each stored pair contains the true value at its address. -/
theorem weight_pair (f : Finset (Fin n) → β) {a : Finset (Fin n) × β}
    (ha : a ∈ byWeight f) : f a.1 = a.2 := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
  rfl

/-- Reading off all weights recovers the increasing list of queried layer numbers. -/
theorem weight_order (f : Finset (Fin n) → β) :
    (byWeight f).map (fun x => x.1.card) = (List.finRange (n + 1)).map Fin.val := by
  simp [byWeight, Function.comp_def, weight_prefix]

/-- The minimizer selected by scanning the replies solves the original n-bit instance. -/
theorem minimum [LinearOrder β] (f : Finset (Fin n) → β)
    (h : ∀ I J : Finset (Fin n), I.card = J.card → f I = f J) :
    ∃ a, (byWeight f).argmin Prod.snd = some a ∧ f a.1 = a.2 ∧
      ∀ I, f a.1 ≤ f I := by
  cases e : (byWeight f).argmin Prod.snd with
  | none =>
    have h0 := List.argmin_eq_none.mp e
    have w := weight_count f
    rw [h0, List.length_nil] at w
    omega
  | some a =>
    have ha : a ∈ (byWeight f).argmin Prod.snd := e
    have he := weight_pair f (List.argmin_mem ha)
    refine ⟨a, rfl, he, fun I => ?_⟩
    have hb : I.card ≤ n := by simpa using Finset.card_le_univ I
    let k : Fin (n + 1) := ⟨I.card, Nat.lt_succ_of_le hb⟩
    have hp : (prefixSet k, f (prefixSet k)) ∈ byWeight f :=
      List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    have hle : a.2 ≤ f (prefixSet k) := List.le_of_mem_argmin hp ha
    rwa [he, ← h (prefixSet k) I (weight_prefix k)]

end Queries

end Qatlib.Papers.AdiabPower02.MainResults.Physical
