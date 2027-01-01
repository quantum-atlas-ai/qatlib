/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ChainBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite invariant bound beyond the unit-width band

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


/-- A bound allowing the normalization D to depend on the degree. -/
theorem accumulated (h : Chain u₀ R η E) (hd : 1 ≤ D) (he : |E| ≤ 2*D) :
    ∑ j ∈ Finset.range R, invariant u₀ E j ≤ 8*(1+D) := by
  have hp : 0 < D := by linarith
  have hi (j : ℕ) : invariant u₀ E j ≤ (1+D)*(u₀ j^2 + u₀ (j+1)^2) := by
    have hu := mul_le_mul_of_nonneg_right he (abs_nonneg (u₀ j*u₀ (j+1)))
    have ht : 2*|u₀ j*u₀ (j+1)| ≤ u₀ j^2+u₀ (j+1)^2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|u₀ j|-|u₀ (j+1)|),sq_abs (u₀ j),sq_abs (u₀ (j+1))]
    rw [← abs_mul] at hu
    rw [invariant,mul_assoc]
    linarith [(abs_le.mp hu).1,mul_le_mul_of_nonneg_left ht hp.le]
  refine (Finset.sum_le_sum fun j _ => hi j).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,mul_comm (8:ℝ)]
  have ha := h.total
  have hb := h.total
  rw [Finset.sum_range_succ] at ha
  rw [Finset.sum_range_succ'] at hb
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [sq_nonneg (u₀ R),sq_nonneg (u₀ 0)]

/-- Bound obtained by summing the almost-conserved quantity over
all available pairs of consecutive layers. -/
theorem upper (h : Chain u₀ R η E) (ha : 0 ≤ η) (hd : 1 ≤ D) (he : |E| ≤ 2*D)
    (hr : 0 < R) :
    invariant u₀ E 0 ≤ 8*(1+D)/R+32*η*R := by
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity),mul_comm]
  have ht (j : ℕ) (hj : j ∈ Finset.range R) :
      invariant u₀ E 0-32*η*R ≤ invariant u₀ E j := by
    linarith [(abs_le.mp (h.drift ha (Finset.mem_range.mp hj))).1]
  have hs := (Finset.sum_le_sum ht).trans (accumulated h hd he)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hs

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
