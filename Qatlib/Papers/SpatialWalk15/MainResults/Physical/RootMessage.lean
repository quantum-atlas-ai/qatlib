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
# The root equation with the exact degree and spectral parameter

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


/-- The first message is the root mismatch multiplied by the root
amplitude, with an explicit residual. -/
theorem Wave.first_message (h : Wave G i R B η E K x y) (hr : 1 ≤ R) (hq : q ≠ 0) :
    ((E-K)/q-valence G i/B^2)*x i =
      radial G i B 1 (message G i B q 0 x) + y i/q := by
  have hi : i ∈ layer G i 0 := by simp [layer_zero]
  have hs := h.geo.child_message hq (r := 0) hr hi x
  rw [root_children,neighbor_count] at hs
  rw [← h.geo.radial_child (r := 0) hr,radial_start]
  apply mul_left_cancel₀ hq
  have ht := h.root
  rw [mul_add,hs,mul_div_cancel₀ _ hq,← mul_assoc q _ (x i),mul_sub,mul_div_cancel₀ _ hq]
  linarith

/-- The norm bound on the first child layer controls the root
coordinate divided by the contracting factor. -/
theorem Wave.root_scaled (h : Wave G i R B η E K x y) (hr : 1 ≤ R)
    (he : E = q+1/q) (hu : |q| ≤ 1) :
    |x i/q| ≤ |K|+4 := by
  have hx := (mass_at (Finset.mem_univ i) x).trans h.unit
  have hy := (mass_at (Finset.mem_univ i) y).trans h.error
  have hp := h.geo.data.tol
  have hh := hy.trans (pow_le_one₀ hp.le (by linarith [h.geo.data.small]))
  have hs : |childSum G i B 0 x i| ≤ 2 := by
    rw [← radial_start G i B (childSum G i B 0 x),h.geo.radial_child hr]
    exact h.bounded hr
  have ht : x i/q = (K-q)*x i+(childSum G i B 0 x i + y i) := by
    have hl := h.root
    rw [he,sub_mul,add_mul,one_div,inv_mul_eq_div] at hl
    linarith
  rw [ht]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hk := mul_le_mul (abs_sub K q) hx (abs_nonneg _) (by positivity)
  linarith [abs_add_le (childSum G i B 0 x i) (y i)]

/-- A small residual after division by the characteristic root,
weighted by the root amplitude. -/
theorem Wave.root_residual (h : Wave G i R B η E K x y) (hr : 1 ≤ R)
    (he : E = q+1/q) (hu : |q| ≤ 1) (hk : |K| * η^2 ≤ 4) :
    |y i/q*x i| ≤ 8*η^2 := by
  rw [div_mul_eq_mul_div,mul_div_assoc,abs_mul]
  have hy := (mass_at (Finset.mem_univ i) y).trans h.error
  have hp := h.geo.data.tol
  have ha := h.root_scaled hr he hu
  refine (mul_le_mul hy ha (abs_nonneg _) (by positivity)).trans ?_
  have hb : η^2*(|K|+4) ≤ 8 := by
    linarith [pow_le_one₀ (n := 2) hp.le (by linarith [h.geo.data.small])]
  linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg η)]

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
