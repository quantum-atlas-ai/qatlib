/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The one closed sum for all values of the input parameter
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}

/-- Direct-sum velocity graph of the target group. -/
def totalGraph : Set (Space × Space) := {p | Moves evolution p.1 p.2}

/-- Add the two full physical generators on the intersection
of their own ambient domains. -/
def commonGraph : Set (Space × Space) := {p |
  ∃ u v, Moves (physical 0) p.1 u ∧ Moves (physical 1) p.1 v ∧ p.2 = u+v}

/-- The graph on the common finitely supported tests. -/
def smallGraph := Set.range (fun w : Domain => (embed w,embed (total w)))

/-- The physical generator sum extends the smaller graph. -/
theorem small_subset : smallGraph ⊆ commonGraph := by
  rintro _ ⟨u,rfl⟩
  refine ⟨_,_,(realized 0).1.2.2.2 u,(realized 1).1.2.2.2 u,?_⟩
  change embed (total u) = embed (generator 0 u) + embed (generator 1 u)
  rw [← sum_eq,LinearMap.add_apply,map_add]

/-- The physical sum on the full intersection is a restriction
of the target generator, including on infinite superpositions. -/
theorem common_subset : commonGraph ⊆ totalGraph := by
  rintro ⟨z,v⟩ ⟨v₁,v₂,h₁,h₂,hv⟩
  change v = v₁+v₂ at hv
  change Moves evolution z v
  rw [hv]
  apply (moves_iff (U := fun _ => target) (fun n => target_realizes (width n))).mpr
  intro n
  have hx : Velocity Wall.right (z n) (v₁ n) :=
    at_component (U := fun i => groups (pos i) 0) h₁ n
  have hy : Velocity (Wall.left (pos n)) (z n) (v₂ n) :=
    at_component (U := fun i => groups (pos i) 1) h₂ n
  exact sum_derivative _ hx hy

/-- The full graph is closed by the skew-adjoint identity. -/
theorem closed : IsClosed totalGraph := by
  have h : totalGraph = ⋂ x, ⋂ y, ⋂ (_ : Moves evolution x y),
      {p : Space × Space | inner ℂ y p.1 + inner ℂ x p.2 = 0} := by
    ext p
    simp only [totalGraph,Set.mem_ofPred_eq,Set.mem_iInter,target_data.2.2 p.1 p.2]
  rw [h]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_const.inner continuous_fst).add
      (continuous_const.inner continuous_snd)) continuous_const

/-- The generator of the fixed target is exactly the closure
of either the common-test sum or the full intersection sum. -/
theorem physical_sum : closure smallGraph = totalGraph ∧ closure commonGraph = totalGraph := by
  have hl : totalGraph ⊆ closure smallGraph := by
    rintro ⟨z,v⟩ h
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨u,hu,hv⟩ := approximate h he
    exact ⟨_,⟨u,rfl⟩,by rw [Prod.dist_eq,max_lt_iff];exact ⟨hu,hv⟩⟩
  have hr := closure_minimal common_subset closed
  have hm := closure_mono small_subset
  exact ⟨Subset.antisymm (hm.trans hr) hl,Subset.antisymm hr (hl.trans hm)⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
