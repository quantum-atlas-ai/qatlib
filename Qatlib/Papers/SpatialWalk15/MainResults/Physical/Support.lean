/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Dominated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Paths and entrywise support of a weighted walk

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

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A weighted matrix does not add edges to the graph. -/
def Supported (G : SimpleGraph V) (H : Matrix V V ℂ) :=
  ∀ i j, ¬ G.Adj i j → H i j = 0

omit [Fintype V] [DecidableEq V] in
/-- Scaled adjacency has real part either 1/d or zero. -/
theorem graph_entry (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) (i j : V) :
    scaledGraph G d i j = if G.Adj i j then ((d⁻¹:ℝ):ℂ) else 0 := by
  simp [scaledGraph,SimpleGraph.adjMatrix_apply,mul_ite]

omit [Fintype V] [DecidableEq V] in
/-- A scalar change of at most a factor of three is admissible. -/
theorem scaled_dominated (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : 0 < d) (ha : |a| ≤ 3) :
    Dominated ((a:ℂ) • scaledGraph G d) (scaledGraph G d) := by
  constructor
  · intro i j
    rw [graph_entry]
    split <;> simp
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,graph_entry]
  split
  · rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd),Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  simp

omit [Fintype V] [DecidableEq V] in
/-- Domination forces every missing edge to have zero matrix element. -/
theorem Dominated.support (h : Dominated H (scaledGraph G d)) : Supported G H := by
  intro i j hn
  have hh := h.2 i j
  rw [graph_entry,ite_eq_right hn,Complex.zero_re,mul_zero] at hh
  exact norm_le_zero_iff.mp hh

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Loopless support forces a zero diagonal. -/
theorem Supported.diagonal (h : Supported G H) (i : V) : H i i = 0 :=
  h i i (by simp)

omit [DecidableRel G.Adj] in
/-- Matrix square between far vertices. -/
theorem Supported.two {i j : V} (h : Supported G H) (he : Far G i j) : (H^2) i j = 0 := by
  rw [sq,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hv : G.Adj i k
  · rw [h k j (fun hk => he.2.2.1 ⟨k,hv,hk⟩),mul_zero]
  rw [h i k hv,zero_mul]

omit [DecidableRel G.Adj] in
/-- The cube is zero in the absence of a length-three walk. -/
theorem Supported.three (h : Supported G H) {i j : V}
    (he : ∀ u v, G.Adj i u → G.Adj u v → G.Adj v j → False) : (H^3) i j = 0 := by
  rw [pow_succ,sq,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv : G.Adj v j
  · rw [Matrix.mul_apply,Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : G.Adj i u
    · rw [h u v (fun hh => he u v hu hh hv),mul_zero,zero_mul]
    rw [h i u hu,zero_mul,zero_mul]
  rw [h v j hv,mul_zero]

omit [DecidableRel G.Adj] in
/-- A site outside all triangles has zero three-step return. -/
theorem Supported.triangle (h : Supported G H) {i : V} (he : TriangleFreeAt G i) :
    (H^3) i i = 0 :=
  h.three fun u v hu hv hi => he ⟨u,v,hu,hv,hi,hi.ne.symm,hu.ne.symm⟩

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
