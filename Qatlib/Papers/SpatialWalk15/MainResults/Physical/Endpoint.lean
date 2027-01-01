/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Clock
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Orientation
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-dimensional search with an explicit probability bound

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}


/-- The forward error fits the same bound as the reverse error. -/
theorem Corrects.forward_bound (h : Prepared H s w z c ε) (hy : Corrects H s w z y c ε) :
    ‖op (plusOracle H (calibration H z ε) w) (s+y) -
      (calibration H z ε:ℂ) • (s+y) - ((ε*amplitude H z:ℝ):ℂ) • direction z‖ ≤
      6*ε^2/(1-c) := by
  rw [hy.forward h,add_sub_cancel_left,norm_smul,h.gap.unit,mul_one,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,le_div_iff₀ (sub_pos.mpr h.gap.bounds.2)]
  nlinarith [mul_nonneg (sq_nonneg ε) h.gap.bounds.1]

/-- Closeness of the physical state itself, not only its target overlap. -/
theorem Prepared.state (h : Prepared H s w z c ε) (hσ : |σ| = 1) :
    ∃ q : ℂ, ‖q‖ = 1 ∧
      ‖walk ((σ:ℂ) • plusOracle H (calibration H z ε) w) (stopping H z ε) s -
        q • direction z‖ ≤ waveCost c*ε := by
  obtain ⟨y,hy⟩ := h.correct
  have hh := oracle_hermitian h.gap.hermitian (calibration H z ε) w
  obtain ⟨q,hq,he⟩ := signed_exchange hh hσ h.clock.1.le h.clock.2
    (hy.forward_bound h) (hy.residual h)
  have ho := hh.smul (show IsSelfAdjoint (σ:ℂ) from Complex.conj_ofReal σ)
  exact ⟨q,hq,(propagate ho _ hy.input he).trans h.cost⟩

/-- A finite lower bound for the success probability of the walk in Lemma 1. -/
theorem Prepared.search (h : Prepared H s w z c ε) (hσ : |σ| = 1) :
    floorProb c - readCost c*ε ≤
      ‖⟪w,walk ((σ:ℂ) • plusOracle H (calibration H z ε) w) (stopping H z ε) s⟫_ℂ‖^2 := by
  obtain ⟨q,hq,he⟩ := h.state hσ
  have hh := (oracle_hermitian h.gap.hermitian (calibration H z ε) w).smul
    (show IsSelfAdjoint (σ:ℂ) from Complex.conj_ofReal σ)
  have ht := read_error h.unit ((walk_norm hh _ s).trans h.gap.unit) h.direction_unit hq he
  rw [h.direction_target,Complex.norm_real,Real.norm_eq_abs,sq_abs,abs_le] at ht
  have hs := (floor_range h.gap.bounds.1 h.gap.bounds.2).2
  have hn : ε^2*floorProb c ≤ ε :=
    (mul_le_of_le_one_right (sq_nonneg ε) hs).trans
      (by nlinarith [h.small.1,h.small.2])
  unfold readCost
  linarith [h.amp_sq,ht.1]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
