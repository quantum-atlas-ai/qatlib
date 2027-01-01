/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.UniformDraw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An unbounded sequence of nonempty regular sample spaces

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
namespace Regular
open Forest Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j u v w x y z : V}
variable {G A : SimpleGraph V} {k r n m R L : ℕ}
variable {a b c d ε δ η σ E B K C M T q : ℝ}


/-- Disjoint complete graphs on k+1 vertices, used only to witness
existence of an admissible labelled sample. -/
def boxes (m k : ℕ) : SimpleGraph (Fin m × Fin (k+1)) where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- The size of each neighborhood is exactly k. -/
theorem boxes_degree (m k : ℕ) : (boxes m k).IsRegularOfDegree k := by
  intro i
  have he : (boxes m k).neighborFinset i =
      ({i.1} : Finset (Fin m)) ×ˢ (Finset.univ.erase i.2) := by
    ext j
    rw [mem_neighborFinset,Finset.mem_product,Finset.mem_singleton,Finset.mem_erase]
    change (i.1 = j.1 ∧ i.2 ≠ j.2) ↔ _
    simp [eq_comm]
  rw [← card_neighborFinset_eq_degree,he,Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_singleton,one_mul,
    Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel]

/-- Labelling these graphs by an initial segment preserves their degrees. -/
theorem legal_multiple (k m : ℕ) : Legal k (m*(k+1)) := by
  let e : Fin m × Fin (k+1) ≃ Fin (m*(k+1)) := finProdFinEquiv
  refine ⟨(boxes m k).map e.toEmbedding,in_family.mpr ((uniform_iff _ _).mpr ?_)⟩
  intro v
  obtain ⟨p,rfl⟩ := e.surjective v
  exact (degree_map_apply (boxes m k) e.toEmbedding p).trans (boxes_degree m k p)

/-- Unboundedly many sizes support the exact uniform probability law. -/
theorem legal_unbounded (k : ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ m, Legal k (f m) ∧ IsProbabilityMeasure (draw (Fin (f m)) k) := by
  refine ⟨fun m => m*(k+1),?_,fun m =>
    ⟨legal_multiple k m,normalized (legal_multiple k m)⟩⟩
  exact tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m (by omega)) tendsto_id

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
