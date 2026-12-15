/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Undirected capacity remaining after an s–t flow

[ApersAuzaLee24], Claim 12, subtracts the amount of flow on each edge in the
direction it is used. A signed, skew-symmetric flow gives that amount by its
absolute value. Its net flow across any source shore equals the value at the
source, while the unsigned amount across that shore is at least the net value.
-/

open scoped BigOperators

namespace Qatlib.Foundations.TerminalFlow.Residual

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A shore contains the source and excludes the sink. -/
def TerminalShore (s t : V) (S : Finset V) : Prop := s ∈ S ∧ t ∉ S

/-- Sum the oriented entries between two finite vertex sets. -/
noncomputable def cross (w : V → V → ℝ) (S T : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ T, w u v

/-- Sum one outgoing orientation of each edge across a shore. -/
noncomputable def cut (w : V → V → ℝ) (S : Finset V) : ℝ := cross w S Sᶜ

/-- The terminal cut is minimal among all shores for the same source and sink. -/
def MinimumShore (w : V → V → ℝ) (s t : V) (S : Finset V) : Prop :=
  TerminalShore s t S ∧ ∀ T, TerminalShore s t T → cut w S ≤ cut w T

omit [DecidableEq V] in
/-- Net flow leaving a vertex. -/
noncomputable def divergence (f : V → V → ℝ) (u : V) : ℝ := ∑ v, f u v

omit [DecidableEq V] in
/-- A feasible signed flow with conservation at all nonterminal vertices. -/
structure Flow (capacity : V → V → ℝ) (s t : V) where
  entry : V → V → ℝ
  skew : ∀ u v, entry u v = -entry v u
  feasible : ∀ u v, |entry u v| ≤ capacity u v
  conserved : ∀ u, u ≠ s → u ≠ t → divergence entry u = 0

variable {w : V → V → ℝ} {s t : V}

omit [DecidableEq V] in
/-- The flow value is the net outflow at the source. -/
noncomputable def Flow.value (F : Flow w s t) : ℝ := divergence F.entry s

omit [DecidableEq V] in
/-- Subtract the amount used in either direction from each undirected edge's weight. -/
noncomputable def Flow.remaining (F : Flow w s t) (u v : V) : ℝ := w u v - |F.entry u v|

omit [DecidableEq V] in
/-- Every edge retains nonnegative weight under a feasible flow. -/
theorem Flow.remaining_nonneg (F : Flow w s t) (u v : V) : 0 ≤ F.remaining u v :=
  sub_nonneg.mpr (F.feasible u v)

omit [Fintype V] [DecidableEq V] in
/-- Skew-symmetric entries sum to zero within a shore. -/
private theorem cross_self_zero (f : V → V → ℝ) (h : ∀ u v, f u v = -f v u) (S : Finset V) :
    cross f S S = 0 := by
  have hf : cross f S S = -cross f S S := by
    unfold cross
    calc
      _ = ∑ v ∈ S, ∑ u ∈ S, f u v := Finset.sum_comm
      _ = ∑ v ∈ S, ∑ u ∈ S, -f v u := by
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => h u v
      _ = _ := by simp only [Finset.sum_neg_distrib]
  linarith only [hf]

/-- The signed cut flow agrees with the source value on each terminal shore. -/
theorem Flow.cut_eq_value (F : Flow w s t) (S : Finset V) (hS : TerminalShore s t S) :
    cut F.entry S = F.value := by
  have hsum : ∑ u ∈ S, divergence F.entry u = cross F.entry S S + cut F.entry S := by
    unfold divergence cut cross
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hd : Disjoint S Sᶜ := Finset.disjoint_left.mpr fun _ hv hc => (Finset.mem_compl.mp hc) hv
    rw [← Finset.sum_union hd, show S ∪ Sᶜ = Finset.univ by simp]
  have hf : ∑ u ∈ S, divergence F.entry u = F.value := by
    refine Finset.sum_eq_single s (fun v hv hvs => F.conserved v hvs ?_) (fun hs => (hs hS.1).elim)
    intro ht
    exact hS.2 (ht ▸ hv)
  rw [cross_self_zero _ F.skew, zero_add, hf] at hsum
  exact hsum.symm

/-- The undirected remaining cut weight is at most the old cut weight minus the flow value. -/
theorem Flow.remaining_cut_le (F : Flow w s t) (S : Finset V) (hS : TerminalShore s t S) :
    cut F.remaining S ≤ cut w S - F.value := by
  have hsum : cut F.remaining S = cut w S - cut (fun u v => |F.entry u v|) S := by
    simp only [cut, cross, Flow.remaining, Finset.sum_sub_distrib]
  rw [hsum, ← F.cut_eq_value S hS]
  apply sub_le_sub_left
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => le_abs_self (F.entry u v)

end Qatlib.Foundations.TerminalFlow.Residual
