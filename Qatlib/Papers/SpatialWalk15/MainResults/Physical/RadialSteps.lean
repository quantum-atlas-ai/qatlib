/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TreeWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Grouping the eigenvector equations over a complete layer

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


/-- Carry a weight at a child to its own parent before summation. -/
theorem Geometry.parent_weight (h : Geometry G i R B η) (hr : r+1 ≤ R) (x f : V → ℝ) :
    radial G i B (r+1) (fun w => f w*(x (parent G i r w)/B)) =
      radial G i B r (fun v => ((∑ w ∈ children G i r v, f w)/B^2)*x v) := by
  rw [radial,radial,← h.tree.fibers hr (fun v w => f w*(x v/B)),pow_succ,
    Finset.sum_div,Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_mul]
  ring

/-- Radial sum of the parent term, separating the error in branching. -/
theorem Geometry.parent_radial (h : Geometry G i R B η) (hr : r+1 ≤ R) (x : V → ℝ) :
    radial G i B (r+1) (fun w => x (parent G i r w)/B) =
      radial G i B r x + radial G i B r (fun v => excess G i r (B^2) v*x v) := by
  have he := h.parent_weight hr x (fun _ => 1)
  simp only [one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] at he
  rw [he,radial,radial,radial,← add_div,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [excess]
  ring

/-- Exact interior three-term recurrence, including the degree
and residual corrections. -/
theorem Wave.exact_step (h : Wave G i R B η E K x y) (hr : r+2 ≤ R) :
    radial G i B (r+2) x - E*radial G i B (r+1) x + radial G i B r x =
      -radial G i B r (fun v => excess G i r (B^2) v*x v) - radial G i B (r+1) y := by
  have hh : r+1 ≤ R := by omega
  have hs (v : V) (hv : v ∈ layer G i (r+1)) :
      x (parent G i r v)/B = E*x v+(-1)*childSum G i B (r+1) x v + (-y v) := by
    linarith [h.interior hh hv]
  have he := radial_linear (x := fun v => x (parent G i r v)/B)
    (g := fun v => -y v) hs B
  have hy : radial G i B (r+1) (fun v => -y v) = -radial G i B (r+1) y := by
    rw [radial,radial,Finset.sum_neg_distrib,neg_div]
  rw [hy,h.geo.parent_radial hh,h.geo.radial_child hr] at he
  linarith

/-- Uniform first-order bound on the error in the recurrence. -/
theorem Wave.step_bound (h : Wave G i R B η E K x y) (hr : r+2 ≤ R) :
    |radial G i B (r+2) x - E*radial G i B (r+1) x + radial G i B r x| ≤ 8*η := by
  have ht : r ≤ R := by omega
  have ha := h.geo.data.tol
  have hu : η^4 ≤ η := pow_le_of_le_one ha.le (by linarith [h.geo.data.small]) (by decide)
  have hx := h.geo.weighted ht (show 0 ≤ 3*η by positivity)
    (fun _ hv => h.geo.data.excess_bound h.geo.tree ht hv) x
  rw [h.exact_step hr]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  linarith [mul_le_mul_of_nonneg_left (h.restrict (layer G i r)) ha.le,
    h.radial_error (show r+1 ≤ R by omega)]

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
