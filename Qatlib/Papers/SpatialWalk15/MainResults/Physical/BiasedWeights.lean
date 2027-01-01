/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CutComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Majorizing every term of a weighted binomial expansion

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
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}
variable {x₀ Z : ℝ} {N : ℕ → ℝ}


/-- The first half of the biased weights is nondecreasing. -/
theorem initial_mono (hx : 1 ≤ x₀) (hr : r ≤ L/2) (ht : t ≤ r) :
    weight L x₀ t ≤ weight L x₀ r := by
  have hp : 0 ≤ x₀ := by linarith
  induction r,ht using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    refine (ih (by omega)).trans ?_
    rw [weight,weight]
    have hh := Nat.choose_le_succ_of_lt_half_left (n := L) (r := i) (by omega)
    exact mul_le_mul (Nat.cast_le.mpr hh) (pow_le_pow_right₀ hx (by omega)) (by positivity)
      (by positivity)

/-- Move the binomial weight one step while advancing the cut by two. -/
theorem Progression.move (h : Progression N Z x₀ L) (hj : stage j < L) :
    N j * (weight L x₀ (stage j+1))^2 ≤ N (j+2)*(weight L x₀ (stage j))^2 := by
  have hh := mul_le_mul_of_nonneg_right (h.step j hj)
    (sq_nonneg (weight L x₀ (stage j)))
  apply le_of_mul_le_mul_right _ (show 0 < ((stage j+1:ℕ):ℝ)^2 by positivity)
  rw [mul_assoc,← mul_pow,weight_step]
  linarith

/-- Iterate the switch inequality to reach any later weight. -/
theorem Progression.later (h : Progression N Z x₀ L) (hl : stage j+r ≤ L) :
    N j * (weight L x₀ (stage j+r))^2 ≤ N (j+2*r)*(weight L x₀ (stage j))^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    let w := weight L x₀ (stage j+r)
    have hw : 0 < w := by
      have hp : 0 < x₀ := by linarith [h.base]
      have hc := Nat.choose_pos (show stage j+r ≤ L by omega)
      unfold w weight
      positivity
    have ht : stage (j+2*r) = stage j+r := by unfold stage; omega
    have hs := h.move (j := j+2*r) (by omega)
    rw [ht] at hs
    rw [show j+2*(r+1) = j+2*r+2 by omega,← Nat.add_assoc (stage j) r 1]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hw)
    unfold w
    have ha := mul_le_mul_of_nonneg_right (ih (by omega))
      (sq_nonneg (weight L x₀ (stage j+r+1)))
    have hb := mul_le_mul_of_nonneg_right hs (sq_nonneg (weight L x₀ (stage j)))
    linarith

/-- A bound on every single weighted term, including terms before the
initial stage. -/
theorem Progression.each (h : Progression N Z x₀ L) (hr : stage j ≤ L/2) (ht : t ≤ L) :
    N j * (weight L x₀ t)^2 ≤ Z*(weight L x₀ (stage j))^2 := by
  rcases le_total t (stage j) with hle|hge
  · have hn : 0 ≤ x₀ := by linarith [h.base]
    have hw : 0 ≤ weight L x₀ t := by unfold weight; positivity
    exact mul_le_mul (h.cap j) (pow_le_pow_left₀ hw (initial_mono h.base hr hle) 2)
      (sq_nonneg _) ((h.nonneg j).trans (h.cap j))
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hge
  exact (h.later ht).trans (mul_le_mul_of_nonneg_right (h.cap _) (sq_nonneg _))

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
