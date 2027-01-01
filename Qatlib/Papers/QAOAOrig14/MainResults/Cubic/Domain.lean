/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.CutBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The optimization domain of Eqs. (34) and (35)

Retain the density of complete four-vertex components as a third
coordinate. The usual two-coordinate domain follows by setting it
to zero. All bounds are for the objective or its expectation.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic

open SimpleGraph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

/-- Nonnegative densities of crossed squares, isolated triangles
and complete four-site components that fit inside the graph. -/
def feasible (s t k : ℝ) : Prop := 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ k ∧ 4*s + 3*t + 4*k ≤ 1

/-- The numerator per vertex, with f indexed by common-neighbor count. -/
def density (s t k : ℝ) (f : ℕ → ℝ) : ℝ :=
  (s+6*k)*f 2 + (4*s+3*t)*f 1 + (3/2-5*s-3*t-6*k)*f 0

/-- Upper bound on the optimal cut per vertex. -/
def budget (s t k : ℝ) : ℝ := 3/2-s-t-2*k

variable {s t k : ℝ}

/-- On this domain the denominator is at least one. -/
theorem feasible.budget_ge (h : feasible s t k) : 1 ≤ budget s t k := by
  unfold budget
  linarith only [h.1,h.2.1,h.2.2.2]

/-- For the nonexceptional case the denominator is at least 7/6. -/
theorem denominator (hs : 0 ≤ s) (h : 4*s+3*t ≤ 1) : 7/6 ≤ budget s t 0 := by
  unfold budget
  linarith

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hd : G.IsRegularOfDegree 3)
include hd

/-- The true counts belong to the required normalized domain. -/
theorem domain [Nonempty V] :
    feasible (S G / (Fintype.card V:ℝ)) (T G / (Fintype.card V:ℝ))
      (K G / (Fintype.card V:ℝ)) := by
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  simp only [← mul_div_assoc, ← add_div]
  rw [div_le_one hn]
  exact_mod_cast vertex_budget hd

variable [Fintype G.edgeSet]

/-- Pull the graph size out of numerator and denominator for any
angle-dependent per-edge formula and any competitor assignment. -/
theorem normalize [Nonempty V] (F : Sym2 V → ℝ) (f : ℕ → ℝ)
    (hf : ∀ e ∈ G.edgeFinset, F e = f (commonCount G e)) (x : V → Bool) :
    let n := (Fintype.card V : ℝ)
    let s := S G / n
    let t := T G / n
    let k := K G / n
    feasible s t k ∧ (∑ e ∈ G.edgeFinset, F e) = n * density s t k f ∧
      cut G.edgeFinset x ≤ n * budget s t k := by
  dsimp only
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  refine ⟨domain hd,?_,(cut_bound x hd).trans_eq ?_⟩
  · rw [sum_types hd F f hf,density]
    field_simp
  · rw [budget]
    field_simp

/-- A lower bound on the normalized expected objective transfers
to a comparison with every possible cut. -/
theorem transfer (F : Sym2 V → ℝ) (f : ℕ → ℝ)
    (hf : ∀ e ∈ G.edgeFinset, F e = f (commonCount G e))
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s t k, feasible s t k → r * budget s t k ≤ density s t k f)
    (x : V → Bool) : r * cut G.edgeFinset x ≤ ∑ e ∈ G.edgeFinset, F e := by
  cases isEmpty_or_nonempty V with
  | inl he =>
    have hzero : G.edgeFinset = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro e
      induction e using Sym2.inductionOn with
      | _ a _ => exact isEmptyElim a
    simp [hzero,cut]
  | inr hv =>
    obtain ⟨hs,he,hc⟩ := normalize hd F f hf x
    rw [he]
    refine (mul_le_mul_of_nonneg_left hc hr).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h _ _ _ hs) (Nat.cast_nonneg _)

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic
