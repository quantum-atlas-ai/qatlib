/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LayerBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A local approximate eigenvector and its boundary equations

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)
variable {S D : Finset V} {x y z₀ f g : V → ℝ} {q t B M K C L₀ : ℝ}
variable {E : ℝ}


/-- Rescaled eigenvector equations with a potential K at the root. -/
structure Wave (G : SimpleGraph V) (i : V) (R : ℕ) (B η E K : ℝ) (x y : V → ℝ) :
    Prop where
  /-- Locally tree-like geometry with controlled branching. -/
  geo : Geometry G i R B η
  /-- At most one unit of norm. -/
  unit : mass Finset.univ x ≤ 1
  /-- Small residual on the whole graph. -/
  error : mass Finset.univ y ≤ η^4
  /-- Component form of the rescaled equation. -/
  atSite : ∀ v, E*x v = (∑ w ∈ G.neighborFinset v, x w)/B +
    (if v = i then K*x v else 0) + y v

/-- The radial boundary equation at the marked vertex. -/
theorem Wave.root (h : Wave G i R B η E K x y) :
    (E-K)*x i = childSum G i B 0 x i + y i := by
  have he := h.atSite i
  rw [ite_eq_left rfl] at he
  rw [childSum,root_children]
  linarith

/-- Interior equation with the parent and children separated. -/
theorem Wave.interior (h : Wave G i R B η E K x y) (hr : r+1 ≤ R)
    (hv : v ∈ layer G i (r+1)) :
    E*x v = x (parent G i r v)/B + childSum G i B (r+1) x v + y v := by
  have hn : v ≠ i := fun he =>
    (in_next.mp hv).2 (further (show reaches G i 0 v from he) (Nat.zero_le _))
  have hp : parent G i r v ∈ G.neighborFinset v := by
    rw [mem_neighborFinset]
    exact (parent_spec hv).2.symm
  rw [h.atSite v,ite_eq_right hn,add_zero,childSum,h.geo.tree.children_eq hr hv,
    ← Finset.sum_erase_add _ x hp,add_div,add_comm (_ / B)]

/-- The x norm on any subset is at most one. -/
theorem Wave.restrict (h : Wave G i R B η E K x y) (S : Finset V) : mass S x ≤ 1 :=
  (mass_mono (Finset.subset_univ _) _).trans h.unit

/-- The residual on any subset is bounded by the same tolerance. -/
theorem Wave.residual (h : Wave G i R B η E K x y) (S : Finset V) : mass S y ≤ η^4 :=
  (mass_mono (Finset.subset_univ _) _).trans h.error

/-- Each radial coordinate of the approximate mode has magnitude at most two. -/
theorem Wave.bounded (h : Wave G i R B η E K x y) (hr : r ≤ R) :
    |radial G i B r x| ≤ 2 :=
  (h.geo.radial_le hr _).trans (by linarith [h.restrict (layer G i r)])

/-- The residual is uniformly small on every layer. -/
theorem Wave.radial_error (h : Wave G i R B η E K x y) (hr : r ≤ R) :
    |radial G i B r y| ≤ 2*η^4 :=
  (h.geo.radial_le hr _).trans (by linarith [h.residual (layer G i r)])

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
