/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LayerNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized layer sums on a ball of controlled branching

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


/-- Local graph geometry with B the square root of the reference degree. -/
structure Geometry (G : SimpleGraph V) (i : V) (R : ℕ) (B η : ℝ) : Prop where
  /-- Positive square-root scale. -/
  base : 0 < B
  /-- Simultaneous degree controls. -/
  data : Accurate G (B^2) η
  /-- No extra edge in the measured ball. -/
  tree : LocalTree G i R
  /-- Cumulative relative size error remains bounded. -/
  budget : 6*η*R ≤ 1

/-- Sum of real coordinates on layer r divided by B^r. -/
def radial (G : SimpleGraph V) (i : V) (B : ℝ) (r : ℕ) (y : V → ℝ) :=
  (∑ v ∈ layer G i r, y v)/B^r

omit [DecidableEq V] in
/-- The initial radial coordinate is the value at the root. -/
theorem radial_start (G : SimpleGraph V) (i : V) (B : ℝ) (y : V → ℝ) :
    radial G i B 0 y = y i := by simp [radial,layer_zero]

/-- The next-layer count at a single parent. -/
theorem Geometry.branching (h : Geometry G i R B η) (hr : r ≤ R)
    (hv : v ∈ layer G i r) :
    ((children G i r v).card:ℝ) ≤ (1+3*η)*B^2 := by
  have hp := h.base
  have he := (abs_le.mp (h.data.excess_bound h.tree hr hv)).2
  rw [excess,sub_le_iff_le_add,div_le_iff₀ (by positivity),add_comm] at he
  exact he

/-- First-order size growth bounds suffice over the entire tree depth. -/
theorem Geometry.growth (h : Geometry G i R B η) (hr : r ≤ R) :
    ((layer G i r).card:ℝ) ≤ (1+6*η*r)*(B^2)^r := by
  have hp := h.base
  have hn := h.data.tol
  induction r with
  | zero => simp [layer_zero]
  | succ r ih =>
    have ht : r ≤ R := by omega
    have hu : 6*η*r ≤ 1 := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht)
      (by positivity)).trans h.budget
    have hf := h.tree.reindex hr (fun _ => (1:ℝ))
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hf
    rw [← hf]
    refine le_trans (Finset.sum_le_sum fun v hv => h.branching ht hv) ?_
    rw [Finset.sum_const,nsmul_eq_mul,pow_succ (B^2) r,Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_right (ih ht) (by positivity)).trans ?_
    have hk : (1+6*η*r)*(1+3*η) ≤ 1+6*η*((r:ℝ)+1) := by
      linarith [mul_le_mul_of_nonneg_right hu hn.le]
    have hj := mul_le_mul_of_nonneg_right hk (show 0 ≤ (B^2)^r * B^2 by positivity)
    linarith

/-- Cauchy–Schwarz after scaling the size of a layer. -/
theorem Geometry.radial_le (h : Geometry G i R B η) (hr : r ≤ R) (x : V → ℝ) :
    |radial G i B r x| ≤ 2 * mass (layer G i r) x := by
  have hp := h.base
  have hn := h.data.tol
  have hu : 6*η*r ≤ 1 := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr)
    (by positivity)).trans h.budget
  have hf : Real.sqrt ((layer G i r).card:ℝ) ≤ 2*B^r := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,(h.growth hr).trans ?_⟩
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm 2 r]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [radial,abs_div,abs_of_pos (by positivity : 0 < B^r),div_le_iff₀ (by positivity)]
  exact (sum_mass _ _).trans ((mul_le_mul_of_nonneg_right hf (mass_nonneg _ _)).trans_eq
    (by ring))

omit [DecidableEq V] in
/-- Uniformly bounded multipliers control the radial average, including
the exact layer norm of the other factor. -/
theorem Geometry.weighted (h : Geometry G i R B η) (hr : r ≤ R) (ha : 0 ≤ a)
    (he : ∀ v ∈ layer G i r, |f v| ≤ a) (x : V → ℝ) :
    |radial G i B r (fun v => f v*x v)| ≤ 2*(a*mass (layer G i r) x) := by
  classical
  exact (h.radial_le hr _).trans (mul_le_mul_of_nonneg_left (mass_mul ha he _) (by norm_num))

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
