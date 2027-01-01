/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.HoldingTest
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.AllMarks
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp contrast of calibrated and uncalibrated evolution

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

/-- The time-independent upper bound at unit multiplier is attained. -/
theorem held_peak (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (he : ⟪w,s⟫_ℂ = (ε:ℂ))
    (hp : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ searchProb (holding (target s)) s w 1 t 1 = 9*ε^2/(1+8*ε^2) := by
  have hh : (0:ℝ) < 1/2 := by norm_num
  have hr := rank_pos hh hp
  let t := Real.pi/2/rankFrequency (1/2) ε
  have ht : rankFrequency (1/2) ε*(-t) = -(Real.pi/2) := by
    rw [mul_neg]
    unfold t
    rw [mul_div_cancel₀ _ hr.ne']
  have hf := rank_deficit hs hw he hh hp (-t)
  dsimp only at hf
  rw [ht,Real.cos_neg,Real.cos_pi_div_two,rank_sq hh.le] at hf
  refine ⟨t,by unfold t; positivity,?_⟩
  rw [held_read,eq_div_iff (by positivity)]
  linarith

/-- One family satisfying Lemma 1 with fixed c=1/2. With the correction
r=1 every target succeeds perfectly. With r=0 every target fails at all
times as the dimension grows. -/
theorem calibration_test (V : Type) [Fintype V] [DecidableEq V]
    (hn : 0 < Fintype.card V) :
    let H := holding (target (initial V))
    Gap H (initial V) (1/2) ∧ ∀ i : V,
      searchProb H (initial V) (ket i) 2 (searchTime (Fintype.card V)) 1 = 1 ∧
      ∀ t : ℝ, searchProb H (initial V) (ket i) 1 t 1 ≤ 9/(Fintype.card V:ℝ) := by
  have hs := initial_norm hn
  have hp := rho_pos hn
  refine ⟨test_gap_half hs,?_⟩
  intro i
  have he : ⟪ket i,initial V⟫_ℂ = (ρ (Fintype.card V):ℂ) := by rw [read_ket,initial_at]
  constructor
  · have ht := held_tuned hs (ket_norm i) he hp
    rw [ρ,div_inv_eq_mul] at ht
    exact ht
  intro t
  refine (held_untuned hs (ket_norm i) he hp (rho_le hn) t).trans ?_
  apply le_trans (div_le_self (by positivity) (by nlinarith [sq_nonneg (ρ (Fintype.card V))]))
  rw [rho_sq]
  exact le_of_eq (by ring)

/-- Explicit asymptotic loss at unit multiplier, uniformly in the clock. -/
theorem uncalibrated (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin n, ∀ t : ℝ,
      searchProb (holding (target (initial (Fin n)))) (initial (Fin n)) (ket i) 1 t 1 < ε := by
  filter_upwards [eventually_gt_atTop 0,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 9).eventually
      (gt_mem_nhds he)] with n hn ht
  intro i t
  have hu := ((calibration_test (Fin n) (by simpa using hn)).2 i).2 t
  rw [Fintype.card_fin] at hu
  exact hu.trans_lt ht

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
