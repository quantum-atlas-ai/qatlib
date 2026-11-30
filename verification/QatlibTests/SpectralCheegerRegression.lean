/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.GraphSpectral.SpectralCheeger.NormalizedGraphGap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Reversible-chain and graph gap regression

An asymmetric two-state chain with positive cross flow exercises the uniform two-sided
bound. A graph with one edge and an isolate exercises the normalized generator convention.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.GraphSpectral.SpectralCheeger
open Qatlib.Concepts.GraphEnergy.ZeroEnergy
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.QuantumGibbs.FormAlgebra.GraphNormalizedChainConstruction (degree_eq_sum_adj)
open scoped BigOperators

namespace QatlibTests.SpectralCheegerRegression

/-- The stationary probabilities of the asymmetric two-state chain. -/
private noncomputable def law (x : Fin 2) : ℝ := if x = 0 then 1 / 3 else 2 / 3

/-- One-step transition probabilities with rates one half and one quarter in opposite directions. -/
private noncomputable def transition (x y : Fin 2) : ℝ :=
  if x = 0 then 1 / 2 else if y = 0 then 1 / 4 else 3 / 4

/-- The asymmetric chain represented by its reversible stationary flow. -/
private noncomputable def chain : ReversibleFlow (Fin 2) :=
  ReversibleFlow.ofKernel law transition
    (by intro x; fin_cases x <;> norm_num [law])
    (by intro x y; fin_cases x <;> fin_cases y <;> norm_num [transition])
    (by intro x; fin_cases x <;> norm_num [Fin.sum_univ_two, transition])
    (by intro x y; fin_cases x <;> fin_cases y <;> norm_num [law, transition])
    (by norm_num [Fin.sum_univ_two, law])

/-- The smaller singleton is admissible and has nonzero stationary mass. -/
private theorem cut_exists : chain.cuts.Nonempty := by
  refine ⟨{0}, (chain.mem_cuts _).mpr ?_⟩
  norm_num [setMass, chain, ReversibleFlow.ofKernel, law]

/-- A nonzero stationary edge flow gives an explicit positive Dirichlet energy. -/
example : chain.energy (indicator {0}) = 1 / 6 := by
  norm_num [ReversibleFlow.energy, Fin.sum_univ_two, indicator, chain, ReversibleFlow.ofKernel,
    law, transition]

/-- The two-state chain has a positive gap and satisfies both conductance bounds. -/
example : 0 < chain.gap ∧ chain.conductance cut_exists ^ 2 / 2 ≤ chain.gap ∧
    chain.gap ≤ 2 * chain.conductance cut_exists := by
  refine ⟨(chain.gap_pos_iff_reachable cut_exists).mpr ?_,
    chain.cheeger_lower cut_exists, chain.cheeger_upper cut_exists⟩
  intro x y _ _
  apply Relation.ReflTransGen.single
  fin_cases x <;> fin_cases y <;> norm_num [chain, ReversibleFlow.ofKernel, law, transition]

/-- A single edge on three vertices, leaving vertex two isolated. -/
private def edgeAndIsolate : SimpleGraph (Fin 3) where
  Adj x y := x ≠ y ∧ x.val < 2 ∧ y.val < 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel edgeAndIsolate.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ x.val < 2 ∧ y.val < 2))

/-- The one-edge graph has positive volume and admits a Cheeger cut on its support. -/
private theorem edge_graph_volume : volume edgeAndIsolate = 2 := by
  simp only [volume, degree_eq_sum_adj, Fin.sum_univ_three]
  norm_num [edgeAndIsolate]

/-- Both normalized-Laplacian bounds apply to the edge even in the presence of the isolate. -/
example : ∃ h : (normalizedGraph edgeAndIsolate).cuts.Nonempty,
    (normalizedGraph edgeAndIsolate).conductance h ^ 2 / 2 ≤
      sInf (normalizedQuotients edgeAndIsolate) ∧
    sInf (normalizedQuotients edgeAndIsolate) ≤
      2 * (normalizedGraph edgeAndIsolate).conductance h := by
  have h := normalizedGraph_cuts_nonempty edgeAndIsolate (x := 0) (y := 1) (by decide)
  exact ⟨h, normalized_cheeger edgeAndIsolate (by rw [edge_graph_volume]; norm_num) h⟩

/-- An isolated row of the generator is zero, while an edge exists elsewhere in the graph. -/
example : edgeAndIsolate.Adj 0 1 ∧
    ∀ y, normalizedLaplacian edgeAndIsolate 2 y = 0 := by
  have h : degree edgeAndIsolate 2 = 0 := by
    norm_num [degree_eq_sum_adj, Fin.sum_univ_three, edgeAndIsolate]
  exact ⟨by decide, (normalizedGraph_isolated edgeAndIsolate h).2.1⟩

#print axioms ReversibleFlow.cheeger_lower
#print axioms ReversibleFlow.cheeger_upper
#print axioms ReversibleFlow.gap_pos_iff_reachable
#print axioms normalizedLaplacian_intertwines
#print axioms normalizedLaplacian_eigenvector
#print axioms normalizedQuotients_eq
#print axioms normalized_cheeger
#print axioms normalizedGraph_gap_pos_iff

end QatlibTests.SpectralCheegerRegression
