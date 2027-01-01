/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparseStarts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Vanishing mean search probability from every common input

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
variable {γ e T : ℝ} {ψ Z : EuclideanSpace ℂ V}


/-- The square of the amplitude is precisely the physical probability. -/
theorem square_amplitude (G : SimpleGraph V) (γ T : ℝ) (ψ : EuclideanSpace ℂ V) (i : V) :
    amplitude G γ T ψ i ^ 2 = fromInput G i γ T ψ := by
  rw [amplitude,read_ket]
  rfl

/-- Sum of probabilities, split at a common amplitude threshold. -/
theorem count_to_total (G : SimpleGraph V) (γ T ε : ℝ) (hψ : ‖ψ‖ = 1) :
    ∑ i, fromInput G i γ T ψ ≤ tally (fun i => ε ≤ amplitude G γ T ψ i) +
      Fintype.card V*ε^2 := by
  have ht (i : V) : fromInput G i γ T ψ ≤
      (if ε ≤ amplitude G γ T ψ i then (1:ℝ) else 0) + ε^2 := by
    rw [← square_amplitude]
    split
    · have hh := (driver_hermitian G γ).sub (mark_hermitian i)
      have hs := norm_inner_le_norm (𝕜 := ℂ) (ket i) (walk (driver G γ-mark i) T ψ)
      rw [walk_norm hh,hψ,ket_norm,mul_one] at hs
      exact (pow_le_one₀ (norm_nonneg _) hs).trans (le_add_of_nonneg_right (sq_nonneg _))
    · next hn =>
      rw [zero_add]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hn) _
  refine (Finset.sum_le_sum fun i _ => ht i).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,tally]

/-- On these sparse random graphs a common input, rate and clock
yield vanishing average probability. The choices may depend on the
whole graph, and only the clock is bounded by C√n. -/
theorem common_start (hc : 0 < C) (he : 0 < ε) :
    Frequent (fun m G => ∀ (γ T : ℝ) (ψ : EuclideanSpace ℂ (Site m)), ‖ψ‖ = 1 →
      0 ≤ T → T ≤ C*Real.sqrt (nodes m) →
      (∑ i, fromInput G i γ T ψ)/(nodes m:ℝ) < ε) := by
  have hp := half_pos he
  apply (sparse_marks hc (Real.sqrt_pos_of_pos hp) hp).implies
  filter_upwards [eventually_gt_atTop 0] with m hm
  intro G hg γ T ψ hψ ht hu
  have hs := count_to_total G γ T (Real.sqrt (ε/2)) hψ
  rw [Real.sq_sqrt hp.le,Fintype.card_fin] at hs
  have hn := nodes_pos hm
  rw [div_lt_iff₀ (by positivity)]
  linarith [hg γ T ψ hψ ht hu]

/-- A necessary failure at some unknown vertex for every common
state, rate and allowed measurement time. -/
theorem failed_mark (hc : 0 < C) (he : 0 < ε) :
    Frequent (fun m G => ∀ (γ T : ℝ) (ψ : EuclideanSpace ℂ (Site m)), ‖ψ‖ = 1 →
      0 ≤ T → T ≤ C*Real.sqrt (nodes m) →
      ∃ i, fromInput G i γ T ψ < ε) := by
  apply (common_start hc he).implies
  filter_upwards [eventually_gt_atTop 0] with m hm
  intro G hg γ T ψ hψ ht hu
  have hn := nodes_pos hm
  have hs := hg γ T ψ hψ ht hu
  rw [div_lt_iff₀ (by positivity)] at hs
  by_contra! h
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  linarith

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
