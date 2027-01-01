/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexTransfer
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Defect
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite Born probabilities for the coherent two-stage procedure

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- Squared projection onto b at the switching time. -/
def blueProbability (u : Vertex m) (γ : ℝ) := ‖⟪blue u,first u γ⟫_ℂ‖^2

/-- Probability of measuring the actual marked vertex after both stages. -/
def success (u : Vertex m) (γ : ℝ) := ‖output u γ u‖^2

/-- Either first-stage parameter used in the paper. -/
def chosen (m : ℕ) (γ : ℝ) := γ = gammaC1 m ∨ γ = 2/(m:ℝ)

/-- Finite bounds on the infidelity at the switch and the eventual
failure probability, uniform over the choice of mark. -/
theorem both (hm : 3 ≤ m) (u : Vertex m) (h : chosen m γ) :
    |blueProbability u γ - 1| ≤ (9+23*Real.pi)^2/(m:ℝ) ∧
    |success u γ - 1| ≤ (7+25*Real.pi)^2/(m:ℝ) := by
  have hp : 0 < m := by omega
  obtain ⟨ha,hb⟩ := two_rates hm u γ h
  have h₁ := failure (first_norm hp u γ) (group_norm hm u 1) (turn_norm _ _ _) ha
  have hz : ‖total_phase m γ‖ = 1 := by
    rw [total_phase,norm_mul,phase₁,phase₂,turn_norm,turn_norm,one_mul]
  have h₂ := marked_failure u (output_norm hp u γ) hz hb
  rw [mul_pow,rho_sq,← mul_div_assoc,mul_one] at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- A sequence of actual physical searches. Marks and the choice of
formula for γ may both depend on M. -/
def experiments (f g : ℕ → ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ (u : Vertex m) (γ : ℝ),
    chosen m γ ∧ f m = blueProbability u γ ∧ g m = success u γ

/-- A uniform O(1/M) failure bound suffices for convergence. -/
theorem perfect {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ m : ℕ in atTop, |f m-1| ≤ C/(m:ℝ)) :
    Tendsto f atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ (tendsto_natCast_atTop_atTop.const_div_atTop C)
  exact h.mono fun m hm => by rwa [Real.norm_eq_abs]

/-- For every such sequence, the probability of the blue state at the
switch and the measured marked probability both tend to one. -/
theorem converges {f g : ℕ → ℝ} (h : experiments f g) :
    Tendsto f atTop (𝓝 1) ∧ Tendsto g atTop (𝓝 1) := by
  have he : ∀ᶠ m : ℕ in atTop,
      |f m - 1| ≤ (9+23*Real.pi)^2/(m:ℝ) ∧ |g m - 1| ≤ (7+25*Real.pi)^2/(m:ℝ) := by
    refine (h.and (eventually_ge_atTop 3)).mono fun m hm => ?_
    obtain ⟨⟨u,γ,hγ,hf,hg⟩,hm⟩ := hm
    rw [hf,hg]
    exact both hm u hγ
  exact ⟨perfect (he.mono fun _ hm => hm.1),perfect (he.mono fun _ hm => hm.2)⟩

/-- Experiments exist for either formula on any marks chosen at
positive orders. -/
theorem realize (rate : ℕ → ℝ) (h : ∀ m, chosen m (rate m)) :
    ∃ f g, experiments f g ∧ Tendsto f atTop (𝓝 1) ∧ Tendsto g atTop (𝓝 1) := by
  have hv : ∀ m : ℕ, ∃ x y, 3 ≤ m → ∃ u : Vertex m,
      x = blueProbability u (rate m) ∧ y = success u (rate m) := by
    intro m
    by_cases hm : 3 ≤ m
    · have hp : 0 < Fintype.card (Vertex m) := by
        rw [card]
        exact Nat.mul_pos (by omega) (by omega)
      obtain ⟨u⟩ := Fintype.card_pos_iff.mp hp
      exact ⟨_,_,fun _ => ⟨u,rfl,rfl⟩⟩
    exact ⟨0,0,fun h => (hm h).elim⟩
  choose f g hfg using hv
  have he : experiments f g := by
    refine (eventually_ge_atTop 3).mono fun m hm => ?_
    obtain ⟨u,hu⟩ := hfg m hm
    exact ⟨u,rate m,h m,hu⟩
  exact ⟨f,g,he,converges he⟩

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
