/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.VertexMass
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.GroundStateFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matching stationary variance with squared amplitude mass

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


open Qatlib.Concepts.GraphSpectral.SpectralCheeger

variable {P : ReversibleFlow V}

/-- Subtract the stationary mean before multiplying by the positive ground state. -/
def centered (P : ReversibleFlow V) (f : V → ℝ) : V → ℝ := fun i => f i - P.mean f

omit [DecidableEq V] in
/-- Centering gives a vector perpendicular to the ground state. -/
theorem center_normal (h : ∀ i, P.mass i = ψ i^2) (f : V → ℝ) :
    (ψ * centered P f) ⬝ᵥ ψ = 0 := by
  have hs : ∑ i, P.mass i * P.mean f = P.mean f := by
    rw [← Finset.sum_mul,P.total,one_mul]
  have he (i : V) : (ψ*centered P f) i*ψ i =
      P.mass i*f i-P.mass i*P.mean f := by
    rw [Pi.mul_apply,centered,h]
    ring
  simp only [dotProduct,he,Finset.sum_sub_distrib,hs]
  exact sub_self _

omit [DecidableEq V] in
/-- Variance of f equals mass of the corresponding perpendicular vector. -/
theorem center_mass (h : ∀ i, P.mass i = ψ i^2) (f : V → ℝ) :
    (ψ * centered P f) ⬝ᵥ (ψ * centered P f) = P.variance f := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.mul_apply,centered,h]
  ring

omit [DecidableEq V] in
/-- The inverse change of variables takes orthogonal vectors to mean-zero functions. -/
theorem uncenter (h : ∀ i, P.mass i = ψ i^2) (hp : ∀ i, 0 < ψ i) (hu : u ⬝ᵥ ψ = 0) :
    centered P (u/ψ) = u/ψ := by
  have hi (i : V) : P.mass i*(u/ψ) i = u i*ψ i := by
    rw [h,sq,mul_assoc]
    have e : ψ i*(u/ψ) i = u i := congrFun (reweight hp u) i
    rw [e,mul_comm]
  have hz : P.mean (u/ψ) = 0 := by
    simp_rw [ReversibleFlow.mean,hi]
    exact hu
  funext i
  simp [centered,hz]

omit [DecidableEq V] in
/-- Translation by a constant has no effect on the edge form. -/
theorem center_energy (P : ReversibleFlow V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ f : V → ℝ) : edgeForm G ψ (centered P f) = edgeForm G ψ f := by
  simp only [edgeForm,costEdge,centered,sub_sub_sub_cancel_right]

omit [DecidableEq V] in
/-- Equation (32) allows one to use just the off-diagonal transition flow. -/
theorem flow_form (hw : ∀ i j, i ≠ j → -E * P.weight i j = edge G ψ i j)
    (f : V → ℝ) : -E*P.energy f = edgeForm G ψ f := by
  rw [ReversibleFlow.energy,edgeForm,← mul_div_assoc]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : i = j
  · simp [he,costEdge]
  rw [← mul_assoc,hw i j he,costEdge]

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
