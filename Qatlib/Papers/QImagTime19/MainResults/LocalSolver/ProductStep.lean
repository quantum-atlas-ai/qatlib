/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.PauliStep
public import Qatlib.Papers.QImagTime19.MainResults.ProductClustering

@[expose] public section

/-!
# Exact QITE action on product inputs

For the product-state example on page 2 of arXiv:1901.07653v3, the
local term does not change the normalized exterior state. Consequently
the selected local gate is exact on the original support, at every
real step size. Its Pauli generator gives an exact finite pulse and
need not solve the approximate linear system in Eq. (5).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Foundations.PureStateMath (HamiltonianEvolution hamiltonianEvolution_unitary)

/-- Factorization only across the chosen cut is sufficient. The two
factors in the amplitude matrix need not be separately normalized. -/
theorem factorized_step {ι D E : Type} [Fintype ι] [Fintype D] [Fintype E]
    [DecidableEq ι] [DecidableEq D] [DecidableEq E] [Nonempty ι]
    (e : ι ≃ E × D) {ψ : State ι} (hψ : ‖ψ‖ = 1)
    {x : E → ℂ} {y : D → ℂ} (hp : amplitude e ψ = vecMulVec x y)
    (A : Matrix D D ℂ) (τ : ℝ) :
    imaginaryStep (lift e A) τ ψ = act (lift e (gate A τ (density e ψ)).val) ψ := by
  have h₀ : traceDist (FilterIdentity.marginal e (imaginaryStep (lift e A) τ ψ))
      (FilterIdentity.marginal e ψ) ≤ 0 := by
    apply OutsideTest.test_bound
    intro B _ _ _
    have h := FilterIdentity.correlation e τ B hψ (FilterIdentity.commute_filter e B A τ)
    rw [effect_lift, ProductClustering.separated e hψ hp] at h
    have hw := Complex.ofReal_ne_zero.mpr (weight_pos (lift e A) τ hψ).ne'
    rw [(mul_eq_zero.mp h).resolve_left hw, norm_zero]
  have he := (outside_certificate e A τ hψ).trans h₀
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (he.antisymm (sq_nonneg _))))

variable {N k : ℕ} {S : Finset (Fin N)}
    {H : Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)}

/-- The actual optimal gate on the original sites realizes the
normalized product-state update exactly, with no auxiliary sites. -/
theorem product_step (hψ : ‖ψ‖ = 1) (hp : ProductClustering.Product ψ)
    (hs : Supported S H) (hk : S.card ≤ k) (τ : ℝ) :
    let U := update S (localTerm S H) τ (LatticeSupport.marginal S ψ)
    LocalUnitary (splitSites S) U ∧ U ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
    ActsOnAtMost k U ∧ imaginaryStep H τ ψ = act U ψ := by
  obtain ⟨x,y,he⟩ := ProductClustering.across hp S
  have h := factorized_step (splitSites S) hψ he (localTerm S H) τ
  rw [recover hs (Finset.Subset.refl S), domain_density] at h
  have hu := update_local S (localTerm S H) τ (LatticeSupport.marginal S ψ)
  exact ⟨hu.1, hu.2, sites_budget S hu.1 hk, h⟩

/-- The Hermitian generator in the main-text sign convention for a
single exact step. It uses only domain matrices. -/
def productGenerator {D : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    (A : Matrix D D ℂ) (τ : ℝ) (ρ : Matrix D D ℂ) : Matrix D D ℂ :=
  (-τ⁻¹) • generator A τ 1 ρ

private theorem product_hermitian {D : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    (G : Matrix D D ℂ) (τ : ℝ) (ρ : Matrix D D ℂ) :
    (productGenerator G τ ρ).IsHermitian := by
  rw [productGenerator, generator]
  apply Matrix.IsHermitian.smul _ (by simp [IsSelfAdjoint])
  apply Matrix.IsHermitian.smul _ (by simp [IsSelfAdjoint])
  exact Matrix.isHermitian_iff_isSelfAdjoint.mpr
    (Unitary.argSelfAdjoint (completion G (τ / (1:ℕ)) ρ)).property

private theorem product_evolution {D : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    (G : Matrix D D ℂ) (τ : ℝ) (ρ : Matrix D D ℂ) (hτ : τ ≠ 0) :
    HamiltonianEvolution (productGenerator G τ ρ) τ = pulse 1 (generator G τ 1 ρ) := by
  have hm : (-τ) • productGenerator G τ ρ = generator G τ 1 ρ := by
    rw [productGenerator, smul_smul, neg_mul_neg, mul_inv_cancel₀ hτ, one_smul]
  have hx := fit_phase (productGenerator G τ ρ) τ 1
  rwa [hm, Nat.cast_one, div_one] at hx

/-- Exact real Pauli expansion and pulse for the product-state example
of Eq. (4). At time zero the displayed rule gives a zero generator. -/
theorem product_pauli (hψ : ‖ψ‖ = 1) (hp : ProductClustering.Product ψ)
    (hs : Supported S H) (hk : S.card ≤ k) (τ : ℝ) :
    let A := productGenerator (localTerm S H) τ (LatticeSupport.marginal S ψ)
    let a := PauliFit.coefficients S A
    let U := lift (splitSites S)
      (HamiltonianEvolution (FitDirection.generator (Resource.PauliTable.test S) a) τ)
    A.IsHermitian ∧ FitDirection.generator (Resource.PauliTable.test S) a = A ∧
      LocalUnitary (splitSites S) U ∧ U ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
      ActsOnAtMost k U ∧ imaginaryStep H τ ψ = act U ψ := by
  intro A a U
  let G := localTerm S H
  let ρ := LatticeSupport.marginal S ψ
  have ha : A.IsHermitian := product_hermitian G τ ρ
  have he : FitDirection.generator (Resource.PauliTable.test S) a = A := PauliFit.expansion S ha
  have hu : U = lift (splitSites S) (HamiltonianEvolution A τ) := by dsimp only [U]; rw [he]
  rw [hu]
  have hv := hamiltonianEvolution_unitary ha τ
  have hl : LocalUnitary (splitSites S) (lift (splitSites S) (HamiltonianEvolution A τ)) :=
    ⟨_, hv, rfl⟩
  refine ⟨ha, he, hl, lift_unitary _ hv, sites_budget S hl hk, ?_⟩
  by_cases hτ : τ = 0
  · rw [hτ]
    simp [imaginaryStep, normalize, lift_one, act_one, NormedSpace.exp_zero, hψ]
  have hx : HamiltonianEvolution A τ = pulse 1 (generator G τ 1 ρ) :=
    product_evolution G τ ρ hτ
  have hy := pulse_action S G τ (by decide : 0 < 1) ψ
  dsimp only at hy
  rw [Nat.cast_one, div_one] at hy
  rw [hx, (product_step hψ hp hs hk τ).2.2.2]
  exact hy.symm

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
