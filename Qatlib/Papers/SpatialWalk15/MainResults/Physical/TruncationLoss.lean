/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CliqueSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform lower bound on the dynamical cost of truncation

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

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V} {D : Finset V}

/-- Omitting the complementary part loses at least ε²/8 when the
retained projector coefficient is 1−ε². This holds at every time. -/
theorem rank_omission (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (he : ⟪w,s⟫_ℂ = (ε:ℂ))
    (hp : 0 < ε) (hu : ε^2 ≤ 1/2) (t : ℝ) :
    ε^2/8 ≤ 1-rankHit s w (1-ε^2) t := by
  have ha : 0 < 1-ε^2 := by linarith
  have hr := rank_pos ha hp
  have hf : rankFrequency (1-ε^2) ε ^ 2 ≤ ε^2 := by
    rw [rank_sq ha.le]
    nlinarith [sq_nonneg (ε^2)]
  have hl : ε^2*(ε^2/8) ≤ (1-ε^2) * ((1-(1-ε^2))^2/4) := by
    rw [sub_sub_cancel]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (ε^2))]
  have hk := hl.trans (rank_loss hs hw he ha hp (by nlinarith) t)
  have hd : 0 ≤ 1-rankHit s w (1-ε^2) t :=
    nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ ε^2*(ε^2/8)).trans hk)
      (by positivity : 0 < rankFrequency (1-ε^2) ε ^ 2)
  exact le_of_mul_le_mul_left (hk.trans (mul_le_mul_of_nonneg_right hf hd)) (by positivity)

/-- Exact complete-graph discrepancy with the dynamics obtained by
dropping the primed adjacency in equation 51. -/
theorem omitted_error (hn : 2 ≤ Fintype.card V) (i : V) (t : ℝ) :
    1/(8*(Fintype.card V:ℝ)) ≤
      hit (⊤ : SimpleGraph V) i (1/(Fintype.card V:ℝ)) (searchTime (Fintype.card V)) -
      rankHit (initial V) (ket i) (1-ρ (Fintype.card V)^2) t := by
  have hp : 0 < Fintype.card V := by omega
  have hu : ρ (Fintype.card V)^2 ≤ 1/2 := by
    rw [rho_sq]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have he : ⟪ket i,initial V⟫_ℂ = (ρ (Fintype.card V):ℂ) := by rw [read_ket,initial_at]
  rw [complete_peak]
  apply le_trans _ (rank_omission (initial_norm hp) (ket_norm i) he (rho_pos hp) hu t)
  rw [rho_sq]
  exact le_of_eq (by ring)

/-- A uniform probability error of order γ²λ₂² is impossible for this
truncation. Even optimizing its time cannot attain such a bound at the
true peak. On the complete graph γ=1/n and λ₂=−1. -/
theorem dynamical_error (C : ℝ) :
    ∀ᶠ n in atTop, ∀ i : Fin n, ∀ t : ℝ,
      C*((1/(n:ℝ))*(-1))^2 <
        |hit (⊤ : SimpleGraph (Fin n)) i (1/(n:ℝ)) (searchTime n) -
          rankHit (initial (Fin n)) (ket i) (1-ρ n^2) t| := by
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (8*C))] with n hn hc
  intro i t
  have hu := omitted_error (V := Fin n) (by simpa using hn) i t
  simp only [Fintype.card_fin] at hu
  refine lt_of_lt_of_le ?_ (hu.trans (le_abs_self _))
  have hp : 0 < n := by omega
  field_simp
  linarith

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
