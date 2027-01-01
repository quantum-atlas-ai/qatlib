/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ExpandGraph
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lifting the local inverse response into a full graph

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

namespace Decoration

variable {δ₀ D : ℝ} {i j : V}
variable {q l : ℕ} {γ : ℝ}
variable {G : SimpleGraph V} {α β : Label} {f : V × Label → ℂ}

/-- Place the seven entries at one selected base vertex. -/
def liftColumn (i : V) (D : ℝ) : EuclideanSpace ℂ (V × Label) :=
  WithLp.toLp 2 fun p => if p.1 = i then column D p.2 else 0

omit [Fintype V] in
/-- The lift vanishes outside the selected fiber. -/
theorem lift_at (i j : V) (a : Label) (D : ℝ) :
    liftColumn i D (j,a) = if j = i then column D a else 0 := rfl

omit [Fintype V] in
/-- On every base vertex the sum of the seven entries is zero. -/
theorem lift_sum (i j : V) (D : ℝ) : totals (liftColumn i D).ofLp j = 0 := by
  by_cases h : j = i
  · simp only [totals,lift_at,ite_eq_left h,column_sum]
  simp [totals,lift_at,h]

/-- Global orthogonality holds before and after scaling. -/
theorem lift_normal (i : V) (D : ℝ) : ⟪initial (V × Label),liftColumn i D⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  simp only [Pi.star_apply,initial_at,← Finset.sum_mul,Fintype.sum_prod_type]
  have hs : ∑ p, ∑ a, liftColumn i D (p,a) = 0 :=
    Finset.sum_eq_zero fun j _ => lift_sum i j D
  rw [hs,zero_mul]

/-- Every external neighborhood contributes exactly zero. -/
theorem lift_action (G : SimpleGraph V) (i j : V) (a : Label) (D : ℝ) :
    op ((expanded G).adjMatrix ℂ) (liftColumn i D) (j,a) =
      if j = i then internal (column D) a else 0 := by
  rw [at_vertex,expanded_action,neighbors]
  simp only [lift_sum,Finset.sum_const_zero,zero_add]
  by_cases h : j = i <;> simp [internal,lift_at,h]

/-- Exact equation for the unnormalized difference vector. -/
theorem lift_equation (G : SimpleGraph V) (i : V) (hd : 2 < D) :
    loss (scaledGraph (expanded G) D) (liftColumn i D) =
      (denominator D:ℂ) • (ket (i,first)-ket (i,second)) := by
  have hn : (D:ℂ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by linarith)
  ext1 p
  obtain ⟨j,a⟩ := p
  rw [loss,PiLp.sub_apply,scaledGraph,map_smul,_root_.smul_apply,PiLp.smul_apply,
    smul_eq_mul,Complex.ofReal_inv,lift_action,lift_at,PiLp.smul_apply,smul_eq_mul,
    PiLp.sub_apply,ket_at,ket_at]
  by_cases h : j = i
  · subst j
    simp only [ite_true,Prod.mk.injEq,true_and]
    apply mul_left_cancel₀ hn
    rw [mul_sub,mul_inv_cancel_left₀ hn,column_action,mul_assoc]
  simp [h]

/-- At the two distinguished coordinates the sum is exactly two. -/
theorem lift_read (i : V) (D : ℝ) :
    ⟪ket (i,first)+ket (i,second),liftColumn i D⟫_ℂ = 2 := by
  rw [inner_add_left,read_ket,read_ket,lift_at,lift_at,ite_eq_left rfl,ite_eq_left rfl]
  exact column_value D

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
