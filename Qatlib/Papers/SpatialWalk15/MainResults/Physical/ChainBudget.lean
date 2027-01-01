/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RadialSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Near conservation along a radial three-term recurrence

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
variable {u₀ : ℕ → ℝ} {κ : ℝ}

/-- Radial data restricted to a finite initial interval. -/
structure Chain (u₀ : ℕ → ℝ) (m : ℕ) (η E : ℝ) : Prop where
  /-- Sum of squares over the interval including its last endpoint. -/
  total : ∑ j ∈ Finset.range (m+1), u₀ j^2 ≤ 4
  /-- Pointwise bound on the same interval. -/
  bound : ∀ j ≤ m, |u₀ j| ≤ 2
  /-- Interior error. -/
  step : ∀ j, j+2 ≤ m → |u₀ (j+2) - E*u₀ (j+1) + u₀ j| ≤ 8*η

/-- Local quadratic invariant of the exact recurrence. -/
def invariant (u₀ : ℕ → ℝ) (E : ℝ) (j : ℕ) :=
  u₀ j^2 + u₀ (j+1)^2 - E*u₀ j*u₀ (j+1)

/-- Local variation of the invariant. -/
theorem Chain.change (h : Chain u₀ m η E) (hr : r+2 ≤ m) :
    |invariant u₀ E (r+1) - invariant u₀ E r| ≤ 32*η := by
  have he : invariant u₀ E (r+1) - invariant u₀ E r =
      (u₀ (r+2) - u₀ r)*(u₀ (r+2) - E*u₀ (r+1) + u₀ r) := by
    unfold invariant
    ring
  have ht : |u₀ (r+2)-u₀ r| ≤ 4 := (abs_sub _ _).trans
    (by linarith [h.bound _ hr,h.bound r (by omega)])
  rw [he,abs_mul]
  exact (mul_le_mul ht (h.step _ hr) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-- The maximum accumulated variation between the start and any location. -/
theorem Chain.drift (h : Chain u₀ m η E) (ha : 0 ≤ η) (hr : r < m) :
    |invariant u₀ E r - invariant u₀ E 0| ≤ 32*η*m := by
  have hh : |invariant u₀ E r - invariant u₀ E 0| ≤ 32*η*r := by
    induction r with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      refine (abs_sub_le _ (invariant u₀ E j) _).trans ?_
      linarith [ih (by omega),h.change (show j+2 ≤ m by omega)]
  exact hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr.le) (by positivity))

/-- The sum of invariants can be bounded above by the available mass. -/
theorem Chain.accumulated (h : Chain u₀ m η E) (he : |E| ≤ 3) :
    ∑ j ∈ Finset.range m, invariant u₀ E j ≤ 24 := by
  have hi (j : ℕ) : invariant u₀ E j ≤ 3*(u₀ j^2 + u₀ (j+1)^2) := by
    have hu := mul_le_mul_of_nonneg_right he (abs_nonneg (u₀ j*u₀ (j+1)))
    have ht : 2*|u₀ j*u₀ (j+1)| ≤ u₀ j^2+u₀ (j+1)^2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|u₀ j|-|u₀ (j+1)|),sq_abs (u₀ j),sq_abs (u₀ (j+1))]
    rw [← abs_mul] at hu
    rw [invariant,mul_assoc]
    linarith [(abs_le.mp hu).1,sq_nonneg (u₀ j),sq_nonneg (u₀ (j+1))]
  refine (Finset.sum_le_sum fun j _ => hi j).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  have ha := h.total
  have hb := h.total
  rw [Finset.sum_range_succ] at ha
  rw [Finset.sum_range_succ'] at hb
  linarith [sq_nonneg (u₀ m),sq_nonneg (u₀ 0)]

/-- A short nearly stationary segment of large radial amplitude
cannot hide at the beginning of a long chain. -/
theorem Chain.low (h : Chain u₀ m η E) (ha : 0 ≤ η) (he : |E| ≤ 3) (hr : r < m) :
    invariant u₀ E r ≤ 24/m+64*η*m := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h0 : invariant u₀ E 0 - 32*η*m ≤ 24/m := by
    rw [le_div_iff₀ hp,mul_comm]
    have ht (j : ℕ) (hj : j ∈ Finset.range m) :
        invariant u₀ E 0 - 32*η*m ≤ invariant u₀ E j := by
      linarith [(abs_le.mp (h.drift ha (Finset.mem_range.mp hj))).1]
    have hs := (Finset.sum_le_sum ht).trans (h.accumulated he)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hs
  linarith [(abs_le.mp (h.drift ha hr)).2]

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
