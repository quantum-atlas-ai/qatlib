/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.EdgeMessage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Damping of the norm of directed edge amplitudes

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


/-- Euclidean norm of the message sent from layer r+1 to r. -/
def edgeMass (G : SimpleGraph V) (i : V) (B q : ℝ) (x : V → ℝ) (r : ℕ) :=
  mass (layer G i (r+1)) (message G i B q r x)

/-- A bound at any outer boundary independent of the inverse root. -/
theorem Wave.terminal (h : Wave G i R B η E K x y) (he : E = q+1/q) (hu : |q| ≤ 1)
    (hr : r+2 ≤ R) : edgeMass G i B q x r ≤ 5 := by
  have hs (v : V) (hv : v ∈ layer G i (r+1)) :
      message G i B q r x v = 1*childSum G i B (r+1) x v + (-q)*x v + y v := by
    rw [one_mul,h.end_value he (by omega) hv]
  have ht := mass_three (y := y) hs
  rw [abs_one,one_mul,abs_neg] at ht
  have ha := h.geo.data.tol
  have hh := h.geo.data.small
  have hc := (h.geo.transport hr x).trans (mul_le_mul_of_nonneg_left
    (h.restrict _) (by positivity))
  have hx := mul_le_mul hu (h.restrict (layer G i (r+1))) (mass_nonneg _ _) zero_le_one
  have hy := (h.residual (layer G i (r+1))).trans
    (pow_le_one₀ ha.le (by linarith))
  exact ht.trans (by linarith)

/-- First-order error bound on the size of each layer message. -/
theorem Wave.norm_step (h : Wave G i R B η E K x y) (he : E = q+1/q)
    (hq : q ≠ 0) (hu : |q| ≤ 1) (ht : |q| * (1+3*η) ≤ t) (hr : r+2 ≤ R) :
    edgeMass G i B q x r ≤ t*edgeMass G i B q x (r+1) + 4*η := by
  have ha := h.geo.data.tol
  have hb : r+1 ≤ R := by omega
  have hs := mass_three (g := fun v => excess G i (r+1) (B^2) v*x v)
    (fun _ hv => h.message_step he hq hr hv)
  have hc := mul_le_mul_of_nonneg_left
    (h.geo.transport hr (message G i B q (r+1) x)) (abs_nonneg q)
  rw [← mul_assoc] at hc
  have hc' := hc.trans (mul_le_mul_of_nonneg_right ht (mass_nonneg _ _))
  have hx := (mass_mul (show 0 ≤ 3*η by positivity)
    (fun _ hv => h.geo.data.excess_bound h.geo.tree hb hv) x).trans
      (mul_le_mul_of_nonneg_left (h.restrict _) (by positivity))
  have hx' := mul_le_mul hu hx (mass_nonneg _ _) zero_le_one
  have hy := (h.residual (layer G i (r+1))).trans
    (pow_le_of_le_one ha.le (by linarith [h.geo.data.small]) (by decide))
  exact hs.trans (by unfold edgeMass; linarith)

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
