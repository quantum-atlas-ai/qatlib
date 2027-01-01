/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ForestSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Euclidean norm estimates for scalar layer coordinates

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


/-- Euclidean norm on the given subset. All coordinates here are real. -/
def mass (S : Finset V) (x : V → ℝ) := Real.sqrt (∑ v ∈ S, x v^2)

omit [Fintype V] [DecidableEq V] in
/-- The mass is nonnegative. -/
theorem mass_nonneg (S : Finset V) (x : V → ℝ) : 0 ≤ mass S x :=
  Real.sqrt_nonneg _

omit [Fintype V] [DecidableEq V] in
/-- Exact square of the restricted norm. -/
theorem mass_sq (S : Finset V) (x : V → ℝ) : mass S x ^ 2 = ∑ v ∈ S, x v^2 :=
  Real.sq_sqrt (by positivity)

omit [Fintype V] [DecidableEq V] in
/-- Restricting the summation cannot increase the norm. -/
theorem mass_mono (h : S ⊆ D) (x : V → ℝ) : mass S x ≤ mass D x :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _))

omit [Fintype V] [DecidableEq V] in
/-- The same coordinates on the set give the same norm. -/
theorem mass_congr (h : ∀ v ∈ S, x v = y v) : mass S x = mass S y :=
  congrArg Real.sqrt (Finset.sum_congr rfl fun v hv => by rw [h v hv])

omit [Fintype V] [DecidableEq V] in
/-- Restricted Cauchy–Schwarz. -/
theorem product_le (S : Finset V) (x y : V → ℝ) :
    |∑ v ∈ S, x v*y v| ≤ mass S x * mass S y := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))).mp
  rw [sq_abs,mul_pow,mass_sq,mass_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq S x y

omit [Fintype V] [DecidableEq V] in
/-- Triangle inequality on a layer. -/
theorem mass_add (S : Finset V) (x y : V → ℝ) :
    mass S (fun v => x v+y v) ≤ mass S x + mass S y := by
  apply (sq_le_sq₀ (mass_nonneg _ _) (add_nonneg (mass_nonneg _ _) (mass_nonneg _ _))).mp
  have he (v : V) : (x v+y v)^2 = x v^2+2*(x v*y v)+y v^2 := by ring
  rw [mass_sq,add_sq,mass_sq,mass_sq]
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith [(abs_le.mp (product_le S x y)).2]

omit [Fintype V] [DecidableEq V] in
/-- A bounded multiplier on each vertex controls the full restricted norm. -/
theorem mass_mul (ha : 0 ≤ a) (h : ∀ v ∈ S, |f v| ≤ a) (x : V → ℝ) :
    mass S (fun v => f v*x v) ≤ a*mass S x := by
  apply (sq_le_sq₀ (mass_nonneg _ _) (mul_nonneg ha (mass_nonneg _ _))).mp
  rw [mass_sq,mul_pow,mass_sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [mul_pow,← sq_abs (f v)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h v hv) 2)
    (sq_nonneg _)

omit [Fintype V] [DecidableEq V] in
/-- Sum of values is controlled by the square root of the set size
and its norm. -/
theorem sum_mass (S : Finset V) (x : V → ℝ) :
    |∑ v ∈ S, x v| ≤ Real.sqrt S.card * mass S x := by
  have ht := product_le S (fun _ => 1) x
  simpa [mass] using ht

omit [Fintype V] [DecidableEq V] in
/-- Component bound whenever the vertex belongs to the observed set. -/
theorem mass_at (hv : v ∈ S) (x : V → ℝ) : |x v| ≤ mass S x := by
  apply (sq_le_sq₀ (abs_nonneg _) (mass_nonneg _ _)).mp
  rw [sq_abs,mass_sq]
  exact Finset.single_le_sum (f := fun k => x k^2) (fun _ _ => sq_nonneg _) hv

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
