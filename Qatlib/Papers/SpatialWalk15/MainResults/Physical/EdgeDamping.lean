/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.EdgeTransport
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Damping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# First-order norm control and signed averaging over children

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


/-- The constant in the first-order edge norm estimate. -/
def edgeFactor (t : ℝ) := 5+4/(1-t)

/-- Positivity of the constant. -/
theorem edgeFactor_pos (ht : t < 1) : 0 < edgeFactor t := by
  have hp : 0 < 1-t := by linarith
  unfold edgeFactor
  positivity

/-- Uniform first-order control of all messages in the inner half
of the ball. -/
theorem Wave.inner_norm (h : Wave G i (reach m) B (widthAt m) E K x y)
    (hd : Damped m E q t) (hr : r ≤ m) :
    edgeMass G i B q x r ≤ edgeFactor t*widthAt m := by
  have hu := hd.bound.trans hd.strict.le
  have hs (j : ℕ) (hj : j < 2*m) :
      edgeMass G i B q x j ≤ t*edgeMass G i B q x (j+1)+4*widthAt m :=
    h.norm_step hd.root hd.nz hu hd.loss (by unfold reach; omega)
  have he := h.geo.data.tol
  have ht := iterate_bound hd.nonneg hd.strict (by positivity)
    (show r+m ≤ 2*m by omega) hs
  have ha := hd.nonneg
  have hf := h.terminal hd.root hu (show r+m+2 ≤ reach m by unfold reach; omega)
  have hh := hd.tail.trans (pow_le_of_le_one he.le
    (by linarith [h.geo.data.small]) (by decide))
  have hn := mul_le_mul hh hf (mass_nonneg _ _) (by positivity)
  refine ht.trans ((add_le_add_left hn _).trans_eq ?_)
  unfold edgeFactor
  ring

/-- Average the degree errors at the children before taking absolute
values. This yields a second-order bound on the parent contribution. -/
theorem Wave.signed_parent (h : Wave G i R B η E K x y) (hr : r+1 ≤ R) :
    |radial G i B (r+1) (fun w => excess G i (r+1) (B^2) w *
      (x (parent G i r w)/B))| ≤ 16*η^2 := by
  have hb := h.geo.base
  have he (v : V) (hv : v ∈ layer G i r) :
      |(∑ w ∈ children G i r v, excess G i (r+1) (B^2) w)/B^2| ≤ 8*η^2 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < B^2),div_le_iff₀ (by positivity)]
    exact h.geo.data.signed_excess h.geo.tree hr hv
  rw [h.geo.parent_weight hr]
  refine (h.geo.weighted (by omega) (by positivity) he x).trans ?_
  linarith [mul_le_mul_of_nonneg_left (h.restrict (layer G i r)) (sq_nonneg η)]

/-- Split the signed radial term into a message and the contribution
from each parent. -/
theorem split_excess (hq : q ≠ 0) (G : SimpleGraph V) (i : V) (B : ℝ)
    (r : ℕ) (x : V → ℝ) :
    radial G i B (r+1) (fun w => excess G i (r+1) (B^2) w*x w) =
      q*radial G i B (r+1) (fun w => excess G i (r+1) (B^2) w*message G i B q r x w) +
      q*radial G i B (r+1) (fun w => excess G i (r+1) (B^2) w*(x (parent G i r w)/B)) := by
  let f := excess G i (r+1) (B^2)
  have he (w : V) (_ : w ∈ layer G i (r+1)) :
      f w*x w = q*(f w*message G i B q r x w) + q*(f w*(x (parent G i r w)/B)) + 0 := by
    conv => lhs; rhs; rw [from_message hq G i B r x w]
    ring
  have hh := radial_linear (x := fun w => f w*x w) (g := fun _ => 0)
    (y := fun w => f w*message G i B q r x w)
    (f := fun w => f w*(x (parent G i r w)/B)) he B
  simpa [radial,f] using hh

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
