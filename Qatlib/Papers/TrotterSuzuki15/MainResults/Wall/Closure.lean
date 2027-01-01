/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical sum has exactly the specified target as its closure
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
variable {w u : Test δ} {a b : ℝ}
variable {U V : ℝ → Gate Ambient}
variable {z x₁ x₂ y₁ y₂ v₁ v₂ : Ambient} {A : Operator (Test δ)}

/-- Full graph of the target generator. -/
def targetGraph : Set (Ambient × Ambient) := {p | Velocity target p.1 p.2}

/-- Graph of the sum on the intersection of the actual
generator domains of both specified active unitary groups. -/
def sumGraph (hd : 0 < δ) : Set (Ambient × Ambient) :=
  {p | ∃ v w, Velocity right p.1 v ∧ Velocity (left hd) p.1 w ∧ p.2 = v+w}

/-- Graph of the infinitesimal sum restricted to the dense
algebraic operator domain used for the Lie brackets. -/
def testGraph (δ : ℝ) :=
  range (fun u : Test δ => (includeTest δ u,includeTest δ (fieldOp δ u)))

/-- The target generator has closed graph by its characterization
as an intersection of continuous pairing conditions. -/
theorem closed_target : IsClosed targetGraph := by
  have h : targetGraph = ⋂ w : Test 1, {p : Ambient × Ambient |
      inner ℂ (includeTest 1 (fieldOp 1 w)) p.1 + inner ℂ (includeTest 1 w) p.2 = 0} := by
    ext p
    rw [targetGraph,Set.mem_ofPred_eq,graph_iff (by norm_num : (0:ℝ) < 1),mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter (fun w =>
    isClosed_eq ((continuous_const.inner continuous_fst).add
      (continuous_const.inner continuous_snd)) continuous_const)

/-- On the common domain the algebraic and physical sums agree. -/
theorem test_subset (hd : 0 < δ) : testGraph δ ⊆ sumGraph hd := by
  rintro _ ⟨u,rfl⟩
  refine ⟨_,_,(right_realizes δ).2.2.2 u,(left_realizes hd).2.2.2 u,?_⟩
  change includeTest δ (fieldOp δ u) = includeTest δ (forward δ u) + includeTest δ (backward δ u)
  rw [← map_add,← LinearMap.add_apply,sum]

/-- The actual intersection sum is closable, with the desired
target as its graph closure. In fact the smaller common test
domain already gives the very same graph closure. -/
theorem closure_sum (hd : 0 < δ) :
    closure (testGraph δ) = targetGraph ∧ closure (sumGraph hd) = targetGraph := by
  have hl : targetGraph ⊆ closure (testGraph δ) := by
    rintro ⟨z,v⟩ h
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨u,hu,hv⟩ := graph_approximation hd h he
    exact ⟨_,⟨u,rfl⟩,by rw [Prod.dist_eq,max_lt_iff];exact ⟨hu,hv⟩⟩
  have hr : closure (sumGraph hd) ⊆ targetGraph := by
    apply closure_minimal _ closed_target
    rintro ⟨z,v⟩ ⟨v₁,v₂,h₁,h₂,hv⟩
    change Velocity target z v
    rw [show v = v₁ + v₂ from hv]
    exact sum_derivative hd h₁ h₂
  have hm := closure_mono (test_subset hd)
  exact ⟨Subset.antisymm (hm.trans hr) hl,Subset.antisymm hr (hl.trans hm)⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
