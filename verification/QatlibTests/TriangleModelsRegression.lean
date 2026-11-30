/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.GraphQuery.TriangleModels.QuerySeparation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Triangle model consumer

An ordinary module checks a nontrivial residue query, exact targets on complete and incomplete
inputs, and a three-query learning path whose final state contains a triangle certificate.
-/

open Qatlib.Foundations.GraphQuery.TriangleModels
open Filter
open scoped BigOperators NNReal

private def triangle : Triangle 3 := ⟨(0, 1, 2), by decide⟩

/-- There is just one increasing triple on three vertices. -/
private theorem triangle_unique (t : Triangle 3) : t = triangle := by
  rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩
  change a < b at hab
  change b < c at hbc
  have ha : a = 0 := by omega
  have hb : b = 1 := by omega
  have hc : c = 2 := by omega
  subst a b c
  rfl

private def residues (e : Edge 3) : ZMod 5 :=
  if e = triangle.ac then 4 else 3

/-- The only witness in the residue example has integer sum ten. -/
private theorem exact_residue_target (target : ℤ) (t : Triangle 3) :
    ExactTriangle (fun e => some (residueWeights residues e)) target t ↔ (10 : ℤ) = target := by
  rw [triangle_unique t]
  change (∃ a b c : ℤ, some 3 = some a ∧ some 3 = some b ∧ some 4 = some c ∧
    a + b + c = target) ↔ (10 : ℤ) = target
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hsum⟩
    rw [← Option.some.inj ha, ← Option.some.inj hb, ← Option.some.inj hc] at hsum
    exact hsum
  · intro h
    exact ⟨3, 3, 4, rfl, rfl, rfl, h⟩

example : (responseOracle id residues (triangle.ac, 3)).2 = 2 := by decide

example : ∃! c : ZMod 5, 3 + 3 + c = 0 := exists_unique_modular_completion 3 3

example : ¬ ModularTriangle (fun _ : Edge 3 => (1 : ZMod 5)) triangle := by
  unfold ModularTriangle
  decide

example : coherentOracle (responseOracle (fun z : ℤ => (z : ZMod 5)) (residueWeights residues)) =
    coherentOracle (responseOracle id residues) := residue_weights_coherent_oracle residues

example : AdjacencyTriangle (adjacencyBits (⊤ : SimpleGraph (Fin 3))) triangle := by
  rw [adjacency_triangle_iff]
  decide

example : ¬ AdjacencyTriangle (adjacencyBits (⊥ : SimpleGraph (Fin 3))) triangle := by
  rw [adjacency_triangle_iff]
  decide

example : ModularTriangle residues triangle := by
  refine (modular_triangle_iff_exact residues triangle).mpr ⟨2, 3, 3, 4, ?_⟩
  decide

example : ¬ ExactTriangle (fun e => if e = triangle.ac then none else some 0) 0 triangle := by
  simp [ExactTriangle]

example : CorrectOutput (ModularTriangle residues)
    (combineTargets (fun k => if k = 2 then some triangle else none)) := by
  apply combine_targets_correct residues
  intro k
  fin_cases k
  · change ¬ ∃ t : Triangle 3, ExactTriangle (fun e => some (residueWeights residues e)) 0 t
    simp [exact_residue_target]
  · change ¬ ∃ t : Triangle 3, ExactTriangle (fun e => some (residueWeights residues e)) 5 t
    simp [exact_residue_target]
  · exact (exact_residue_target 10 triangle).mpr rfl

private def a₀ : LoadArc (Edge 3) := ⟨(∅, triangle.ab), by decide⟩
private def a₁ : LoadArc (Edge 3) := ⟨({triangle.ab}, triangle.bc), by decide⟩
private def a₂ : LoadArc (Edge 3) := ⟨({triangle.ab, triangle.bc}, triangle.ac), by decide⟩

private def pathArcs : Finset (LoadArc (Edge 3)) := {a₀, a₁, a₂}

private noncomputable def path : CertificateFlow 3 where
  arcs := pathArcs
  weight := fun _ => 1
  weight_pos := by simp
  flow := fun _ _ => 1
  root := by
    intro _
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [show (pathArcs.filter fun a => a.source = ∅).card = 1 by decide]
    exact Nat.cast_one
  balance := by
    intro t s hs ht
    rw [triangle_unique t] at ht
    have h : ∀ s : Finset (Edge 3), s ≠ ∅ → ¬ triangle.edges ⊆ s →
        (pathArcs.filter fun a => a.target = s).card =
          (pathArcs.filter fun a => a.source = s).card := by decide
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact congrArg (fun k : ℕ => (k : ℝ≥0)) (h s hs ht)

example : path.negativeCost = 3 := by
  have hc : pathArcs.card = 3 := by decide
  simp [CertificateFlow.negativeCost, path, hc]

example : path.positiveCost = 3 := by
  have hc : pathArcs.card = 3 := by decide
  have henergy (t : Triangle 3) : path.energy t = 3 := by
    simp [CertificateFlow.energy, path, hc]
  apply le_antisymm ((path.positive_cost_le_iff 3).mpr fun t => (henergy t).le)
  rw [← henergy triangle]
  exact (path.positive_cost_le_iff _).mp le_rfl triangle

example : ∃ t, ModularTriangle residues t ∧ path.energy t ≤ path.positiveCost := by
  have hp : ∃ t, ModularTriangle residues t := ⟨triangle, by unfold ModularTriangle; decide⟩
  obtain ⟨t, ht, he, _⟩ := path.flow_for_positive_input modular_uses_triangle_certificate hp
  exact ⟨t, ht, he⟩

example : ∀ᶠ n : ℕ in atTop, unweightedUpperRate 2 n < restrictedLowerRate n := by
  have h := eventually_unweighted_cost_lt (u := unweightedUpperRate 2)
    (w := restrictedLowerRate) (l := restrictedLowerRate) (C := 1) (cW := 1) (cL := 1)
    (k := 2) (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall (fun _ => by simp))
    (Eventually.of_forall (fun _ => by simp))
    (Eventually.of_forall (fun _ => by simp))
  exact h.mono fun _ hn => hn.1

#print axioms Triangle.edges_card
#print axioms Triangle.vertices_card
#print axioms adjacency_triangle_iff
#print axioms adjacency_triangle_iff_pairwise
#print axioms adjacency_triangle_iff_zero_weight
#print axioms coherent_oracle_apply
#print axioms residue_weights_oracle
#print axioms residue_weights_coherent_oracle
#print axioms residue_query_compute_uncompute
#print axioms modular_triangle_iff_exact
#print axioms exists_unique_modular_completion
#print axioms CertificateFlow.flow_for_positive_input
#print axioms combine_targets_correct
#print axioms combine_targets_failure_count
#print axioms target_query_budget
#print axioms unweighted_rate_isLittleO
#print axioms restricted_lower_of_simulation
#print axioms eventually_unweighted_cost_lt
#print axioms separation_of_modular_lower
