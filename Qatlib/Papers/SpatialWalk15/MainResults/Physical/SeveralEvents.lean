/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparseBell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Combining actual graph events without sample independence

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

omit [DecidableEq V] in
/-- Probability of failing a conjunction. -/
theorem failed_and {P Q : SimpleGraph V → Prop}
    (h : chance p {G | ¬ P G} ≤ a) (g : chance p {G | ¬ Q G} ≤ b) :
    chance p {G | ¬ (P G ∧ Q G)} ≤ a+b := by
  refine (measureReal_mono (μ := binomialRandom V p) ?_).trans
    ((measureReal_union_le {G | ¬ P G} {G | ¬ Q G}).trans (add_le_add h g))
  intro G hG
  by_cases hp : P G
  · exact Or.inr fun hq => hG ⟨hp,hq⟩
  exact Or.inl hp

omit [DecidableEq V] in
/-- A deterministic implication on good samples gives a lower bound on
the probability of the conclusion. -/
theorem success_on {P Q : SimpleGraph V → Prop} (h : chance p {G | ¬ P G} ≤ a)
    (hh : ∀ G, P G → Q G) :
    1-a ≤ chance p {G | Q G} := by
  have he : chance p {G | ¬ P G} = 1-chance p {G | P G} :=
    probReal_compl_eq_one_sub (graph_measurable {G | P G})
  exact le_trans (by linarith : 1-a ≤ chance p {G | P G}) (measureReal_mono fun G => hh G)

omit [DecidableEq V] in
/-- If the conclusion itself includes the conditioning event,
conditioning can only raise its probability. -/
theorem condition_lower {P Q : SimpleGraph V → Prop}
    (h : a ≤ chance p {G | P G ∧ Q G}) (ha : 0 < a) :
    a ≤ chance p {G | P G ∧ Q G}/chance p {G | P G} := by
  have hu : chance p {G | P G ∧ Q G} ≤ chance p {G | P G} :=
    measureReal_mono fun _ hG => hG.1
  have hv : chance p {G | P G} ≤ 1 := by
    have hl := probReal_compl_eq_one_sub (μ := binomialRandom V p) (graph_measurable {G | P G})
    unfold chance
    linarith [measureReal_nonneg (μ := binomialRandom V p) (s := {G | P G}ᶜ)]
  rw [le_div_iff₀ ((ha.trans_le h).trans_le hu)]
  exact le_trans (mul_le_of_le_one_right ha.le hv) h

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
