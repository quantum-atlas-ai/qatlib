/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.FixedDepth
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Finite joint laws of signed regular paths

The arity, degree and number of grid steps are fixed before
taking the size limit. All classical events on the same grid
are measured under a single law. The weights here concern the
sampling of instances alone.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular

open Filter Topology
open scoped Classical

/-- A law on paths of regular instances. Samples are finite,
and the points of a path use common site and clause labels.
Only the indices from zero to L will be used. -/
structure Law (k D L : ℕ) where
  /-- Number of vertices minus one. -/
  sites : ℕ
  /-- Number of clauses minus one. -/
  clauses : ℕ
  /-- Number of possible paths. -/
  count : ℕ
  /-- Edge incidence sets by outcome and grid index. -/
  edges : Fin count → ℕ → Fin (clauses+1) → Finset (Fin (sites+1))
  /-- Signs by outcome and grid index. -/
  signs : Fin count → ℕ → Fin (clauses+1) → Bool
  /-- Probability assigned to each path. -/
  mass : Fin count → ℝ
  /-- Nonnegative weights. -/
  nonneg : ∀ ω, 0 ≤ mass ω
  /-- Total mass one. -/
  total : ∑ ω, mass ω = 1
  /-- Each sampled clause has k+1 distinct sites. -/
  arity : ∀ ω, ∀ i ≤ L, uniform (edges ω i) k
  /-- Each sampled instance is regular of degree D+1. -/
  degree : ∀ ω, ∀ i ≤ L, regular (edges ω i) D

namespace Law

variable {k D L : ℕ}

/-- Failure probability of the tree property, conditional on a
sampled graph, for a uniformly chosen root clause. -/
def rootError (X : Law k D L) (p i : ℕ) (ω : Fin X.count) : ℝ :=
  (faults (X.edges ω i) p).card / (↑(X.clauses+1:ℕ) : ℝ)

/-- The mean probability of an exceptional root in the sampled law. -/
def meanError (X : Law k D L) (p i : ℕ) : ℝ :=
  ∑ ω, X.mass ω * X.rootError p i ω

/-- An event has probability tending to one under the given sequence
of finite joint laws. -/
def typical (S : ℕ → Law k D L) (P : ∀ j, Fin (S j).count → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    (∑ ω, if P j ω then 0 else (S j).mass ω) < ε

variable {S : ℕ → Law k D L} {P Q : ∀ j, Fin (S j).count → Prop}

/-- The two events need not be independent. -/
theorem both (hp : typical S P) (hq : typical S Q) :
    typical S (fun j ω => P j ω ∧ Q j ω) := by
  intro ε hε
  filter_upwards [hp _ (half_pos hε),hq _ (half_pos hε)] with j h₁ h₂
  have h := add_lt_add h₁ h₂
  rw [add_halves,← Finset.sum_add_distrib] at h
  refine lt_of_le_of_lt (Finset.sum_le_sum fun ω _ => ?_) h
  have hn := (S j).nonneg ω
  by_cases hP : P j ω <;> by_cases hQ : Q j ω <;> simp [hP,hQ,hn]

/-- A fixed finite set of marginal events can be imposed jointly. -/
theorem all_of_finite (s : Finset ℕ) (A : ℕ → ∀ j, Fin (S j).count → Prop)
    (h : ∀ i ∈ s, typical S (A i)) :
    typical S (fun j ω => ∀ i ∈ s, A i j ω) := by
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact Eventually.of_forall fun j => by simp [hε]
  | @insert i s _ ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    exact both h.1 (ih h.2)

/-- Eventually at least one path of positive mass has the property. -/
theorem witness (hp : typical S P) :
    ∀ᶠ j in atTop, ∃ ω, 0 < (S j).mass ω ∧ P j ω := by
  filter_upwards [hp 1 zero_lt_one] with j h
  by_contra! hn
  apply h.not_ge
  rw [← (S j).total]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hw : 0 < (S j).mass ω
  · simp [hn ω hw]
  · split
    · exact le_of_not_gt hw
    · exact le_rfl

/-- Markov's inequality for the proportion of exceptional clauses.
Only the mean failure probability of a uniform root is required. -/
theorem few_faults {p i : ℕ} (h : Tendsto (fun j => (S j).meanError p i) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) : typical S (fun j ω => (S j).rootError p i ω < δ) := by
  intro ε hε
  filter_upwards [h.eventually (Iio_mem_nhds (mul_pos hε hδ))] with j hj
  apply lt_of_mul_lt_mul_right _ hδ.le
  rw [Finset.sum_mul]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun ω _ => ?_) (show (S j).meanError p i < ε*δ from hj)
  have hn := (S j).nonneg ω
  split
  · rw [zero_mul]
    exact mul_nonneg hn (by unfold rootError; positivity)
  · rename_i he
    exact mul_le_mul_of_nonneg_left (le_of_not_gt he) hn

end Law

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular
