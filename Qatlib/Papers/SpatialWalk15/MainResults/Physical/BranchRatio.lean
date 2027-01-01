/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ChangeEdge
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TwoSwitch
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ChainBudget
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RealResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Radial normalization on a regular tree ball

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
namespace Regular
open Forest Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j u v w x y z : V}
variable {G A : SimpleGraph V} {k r n m R L : ℕ}
variable {a b c d ε δ η σ E B K C M T q : ℝ}
variable {D : ℝ} {f g : V → ℝ} {u₀ : ℕ → ℝ} {e : ℝ}


/-- B is the square root of the number of children at a nonroot,
b is the correction at the root and D converts energy units. -/
structure Units (k : ℕ) (B b D : ℝ) : Prop where
  /-- Positive branching scale. -/
  pos : 0 < B
  /-- Nonroot child count. -/
  square : B^2 = (k:ℝ)-1
  /-- Root child count. -/
  ratio : b*B^2 = k
  /-- Lower bound for the correction. -/
  lower : 1 ≤ b
  /-- Upper bound for the correction. -/
  upper : b ≤ 2
  /-- Energy scale for the fixed rate. -/
  rate : D*(1/k) = 1/B
  /-- The scale has a positive lower bound. -/
  large : 1 ≤ D

/-- These units exist for every integral degree at least two. -/
theorem units (hk : 2 ≤ k) : ∃ B b D, Units k B b D := by
  have ht : (2:ℝ) ≤ k := by exact_mod_cast hk
  let B := Real.sqrt ((k:ℝ)-1)
  have hp : 0 < B := Real.sqrt_pos_of_pos (by linarith)
  have hh : B^2 = (k:ℝ)-1 := Real.sq_sqrt (by linarith)
  have hd : (0:ℝ) < k := by linarith
  refine ⟨B,k/B^2,k/B,hp,hh,div_mul_cancel₀ _ (by positivity),?_,?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · field_simp
  rw [le_div_iff₀ hp]
  nlinarith [sq_nonneg (B-1)]

/-- A root and ball on a regular graph with this normalization. -/
structure Neighborhood (G : SimpleGraph V) (i : V) (k R : ℕ) (B b D : ℝ) : Prop where
  /-- Regularity. -/
  rows : UniformDegree G k
  /-- Scales. -/
  units : Units k B b D
  /-- No defective edge. -/
  tree : LocalTree G i R

/-- Only the root lacks a parent. -/
def factor (b : ℝ) (r : ℕ) := if r = 0 then b else 1

/-- Corrected radial sum absorbing the first-layer exception. -/
def shell (G : SimpleGraph V) (i : V) (B b : ℝ) (f : V → ℝ) (r : ℕ) :=
  factor b r * radial G i B r f

/-- Exact number of children at every vertex of the observed layers. -/
theorem Neighborhood.count (h : Neighborhood G i k R B b D)
    (hr : r ≤ R) (hv : v ∈ layer G i r) :
    ((children G i r v).card:ℝ) = factor b r * B^2 := by
  cases r with
  | zero =>
    rw [layer_zero,Finset.mem_singleton] at hv
    subst v
    rw [root_children,neighbor_count,h.rows,factor,ite_eq_left rfl,h.units.ratio]
  | succ r =>
    rw [h.tree.child_card hr hv,h.rows,h.units.square,factor,ite_eq_right (by omega),one_mul]

/-- A factor of two in the number of vertices suffices, independent
of the radius. -/
theorem Neighborhood.card (h : Neighborhood G i k R B b D) (hr : r ≤ R) :
    ((layer G i r).card:ℝ) ≤ 2*(B^2)^r := by
  induction r with
  | zero => simp [layer_zero]
  | succ r ih =>
    have he := h.tree.reindex hr (fun _ => (1:ℝ))
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at he
    rw [← he,Finset.sum_congr rfl (fun _ hv => h.count (by omega : r ≤ R) hv),
      Finset.sum_const,nsmul_eq_mul,pow_succ (B^2) r]
    cases r with
    | zero =>
      simp [layer_zero,factor]
      exact mul_le_mul_of_nonneg_right h.units.upper (sq_nonneg _)
    | succ r =>
      rw [factor,ite_eq_right (by omega),one_mul,← mul_assoc (2:ℝ)]
      exact mul_le_mul_of_nonneg_right (ih (by omega)) (sq_nonneg _)

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
