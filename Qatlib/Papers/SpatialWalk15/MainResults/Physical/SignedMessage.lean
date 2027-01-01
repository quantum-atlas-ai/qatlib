/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.EdgeDamping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second-order accuracy of the signed radial message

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


/-- Second-order radial control of branching error in the inner layers.
The part not covered by signed averaging has a first-order factor twice. -/
theorem Wave.second_order (h : Wave G i (reach m) B (widthAt m) E K x y)
    (hd : Damped m E q t) (hr : r ≤ m) :
    |radial G i B (r+1) (fun w => excess G i (r+1) (B^2) w*x w)| ≤
      (6*edgeFactor t+16)*widthAt m^2 := by
  have hh : r+1 ≤ reach m := by unfold reach; omega
  have hp := h.geo.data.tol
  have hu := hd.bound.trans hd.strict.le
  have he := h.geo.weighted hh (show 0 ≤ 3*widthAt m by positivity)
    (fun _ hw => h.geo.data.excess_bound h.geo.tree hh hw) (message G i B q r x)
  have hs := h.inner_norm hd hr
  unfold edgeMass at hs
  rw [split_excess hd.nz]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h1 := mul_le_mul hu he (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul hu (h.signed_parent hh) (abs_nonneg _) zero_le_one
  linarith [mul_le_mul_of_nonneg_left hs hp.le]

/-- Absolute value taken only after summing the messages at a given depth. -/
def messageSum (G : SimpleGraph V) (i : V) (B q : ℝ) (x : V → ℝ) (r : ℕ) :=
  |radial G i B (r+1) (message G i B q r x)|

/-- The signed recurrence inherits the smaller error. -/
theorem Wave.signed_step (h : Wave G i (reach m) B (widthAt m) E K x y)
    (hd : Damped m E q t) (hr : r < m) :
    messageSum G i B q x r ≤
      t*messageSum G i B q x (r+1) + (6*edgeFactor t+18)*widthAt m^2 := by
  have hh : r+2 ≤ reach m := by unfold reach; omega
  have ha : r+1 ≤ reach m := by omega
  have he := radial_linear (x := message G i B q r x) (g := y)
    (f := fun v => excess G i (r+1) (B^2) v*x v)
    (fun _ hv => h.message_step hd.root hd.nz hh hv) B
  rw [h.geo.radial_child hh] at he
  have hu := hd.bound.trans hd.strict.le
  have hp := h.geo.data.tol
  have hb : widthAt m^4 ≤ widthAt m^2 :=
    pow_le_pow_of_le_one hp.le (by linarith [h.geo.data.small]) (by decide)
  unfold messageSum
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul]
  have hs := mul_le_mul hu (h.second_order hd hr.le) (abs_nonneg _) zero_le_one
  have ht := mul_le_mul_of_nonneg_right hd.bound
    (abs_nonneg (radial G i B (r+2) (message G i B q (r+1) x)))
  linarith [h.radial_error ha]

/-- The full second-order error constant for the root equation. -/
def signedFactor (t : ℝ) := 10+(6*edgeFactor t+18)/(1-t)

/-- Two applications of contraction give a sharp signed root estimate. -/
theorem Wave.message_bound (h : Wave G i (reach m) B (widthAt m) E K x y)
    (hd : Damped m E q t) :
    messageSum G i B q x 0 ≤ signedFactor t*widthAt m^2 := by
  have he := edgeFactor_pos hd.strict
  have ht := iterate_bound (F := messageSum G i B q x) hd.nonneg hd.strict
    (show 0 ≤ (6*edgeFactor t+18)*widthAt m^2 by positivity)
    (show 0+m ≤ m by omega) (fun _ hr => h.signed_step hd hr)
  rw [zero_add] at ht
  have hs := h.geo.radial_le (show m+1 ≤ reach m by unfold reach; omega)
    (message G i B q m x)
  have hf := h.terminal hd.root (hd.bound.trans hd.strict.le)
    (show m+2 ≤ reach m by unfold reach; omega)
  have hx : messageSum G i B q x m ≤ 10 := hs.trans (by unfold edgeMass at hf; linarith)
  have hn := mul_le_mul hd.tail hx (abs_nonneg _) (sq_nonneg _)
  refine ht.trans ((add_le_add_left hn _).trans_eq ?_)
  unfold signedFactor
  ring

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
