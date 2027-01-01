/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LayerGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Energy budgets for radial coordinates and child sums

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


/-- Sum over children with the same denominator as the scaled
adjacency matrix. -/
def childSum (G : SimpleGraph V) (i : V) (B : ℝ) (r : ℕ) (x : V → ℝ) (v : V) :=
  (∑ w ∈ children G i r v, x w)/B

/-- Disjoint layers use at most the available squared norm. -/
theorem layer_total (G : SimpleGraph V) (i : V) (N : ℕ) (x : V → ℝ) :
    ∑ r ∈ Finset.range N, mass (layer G i r) x ^ 2 ≤ mass Finset.univ x ^ 2 := by
  have hd : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint (layer G i) :=
    fun _ _ _ _ h => separate G i h
  simp only [mass_sq]
  rw [← Finset.sum_biUnion hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- The sum of the squares of all radial coordinates stays bounded. -/
theorem Geometry.radial_total (h : Geometry G i R B η) (hx : mass Finset.univ x ≤ 1) :
    ∑ r ∈ Finset.range (R+1), radial G i B r x ^ 2 ≤ 4 := by
  have he (r : ℕ) (hr : r ∈ Finset.range (R+1)) :
      radial G i B r x ^ 2 ≤ 4*mass (layer G i r) x ^ 2 := by
    have ht : r ≤ R := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (h.radial_le ht x) 2).trans_eq (by ring)
  refine (Finset.sum_le_sum he).trans ?_
  rw [← Finset.mul_sum]
  linarith [layer_total G i (R+1) x,pow_le_one₀ (n := 2) (mass_nonneg _ _) hx]

/-- Norm of a normalized child sum on a single layer. -/
theorem Geometry.transport (h : Geometry G i R B η) (hr : r+1 ≤ R) (x : V → ℝ) :
    mass (layer G i r) (childSum G i B r x) ≤
      (1+3*η)*mass (layer G i (r+1)) x := by
  have hb := h.base
  have he := h.data.tol
  apply (sq_le_sq₀ (mass_nonneg _ _) (mul_nonneg (by positivity) (mass_nonneg _ _))).mp
  rw [mass_sq,mul_pow,mass_sq,← h.tree.reindex hr,Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  have hu := sum_mass (children G i r v) x
  have hx := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),mass_sq] at hx
  rw [childSum,div_pow,div_le_iff₀ (by positivity)]
  have hf : ((children G i r v).card:ℝ) ≤ (1+3*η)^2*B^2 :=
    (h.branching (by omega) hv).trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  exact hx.trans ((mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq (by ring))

omit [DecidableEq V] in
/-- Shifting the radial sum one layer absorbs the child denominator. -/
theorem Geometry.radial_child (h : Geometry G i R B η) (hr : r+1 ≤ R) (x : V → ℝ) :
    radial G i B r (childSum G i B r x) = radial G i B (r+1) x := by
  rw [radial,radial]
  simp only [childSum,← Finset.sum_div,h.tree.reindex hr,pow_succ B r]
  ring

omit [DecidableEq V] in
/-- Linear combination of layer sums, assuming the identity only on
the layer being summed. -/
theorem radial_linear (he : ∀ v ∈ layer G i r, x v = a*y v+b*f v+g v) (B : ℝ) :
    radial G i B r x = a*radial G i B r y + b*radial G i B r f + radial G i B r g := by
  unfold radial
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum]
  ring

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
