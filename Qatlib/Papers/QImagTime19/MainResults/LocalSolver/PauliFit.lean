/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FitTargets
public import Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Real coefficients for the actual local Pauli family

The normal equations of Eqs. (8)–(14) in arXiv:1901.07653v3 refer
to generators on the joint register. The coefficients here are computed
from a domain matrix alone. Their synthesized generator is its physical
lift, and other solutions of the real system have the same action on
the input state, even for a singular Gram matrix.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open scoped ComplexOrder
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open LatticeSupport Resource.PauliTable RealFit

namespace PauliFit

variable {N : ℕ} (T : Finset (Fin N))

/-- The Pauli family acting on the chosen sites of the joint state. -/
def family (w : Label T) : Matrix (Bits N) (Bits N) ℂ :=
  lift (splitSites T) (test T w)

/-- The real coefficients of a local Hermitian matrix in the ordering
used for Pauli tomography on the physical domain. -/
def coefficients (A : Matrix (T → Bool) (T → Bool) ℂ) (w : Label T) : ℝ :=
  ((1/2:ℂ) ^ T.card * moments T A w).re

theorem expansion {A : Matrix (T → Bool) (T → Bool) ℂ} (ha : A.IsHermitian) :
    FitDirection.generator (test T) (coefficients T A) = A := by
  have hm (w : Label T) : star (moments T A w) = moments T A w := by
    rw [moments, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, ha.eq,
      (hermitian T w).eq, Matrix.trace_mul_comm]
  refine Eq.trans ?_ (recovery T A)
  unfold FitDirection.generator reconstruct
  refine Finset.sum_congr rfl fun w _ => ?_
  have h : (coefficients T A w:ℂ) = (1/2:ℂ) ^ T.card * moments T A w := by
    apply Complex.conj_eq_iff_re.mp
    change star ((1/2:ℂ) ^ T.card * moments T A w) = _
    rw [star_mul, hm, star_pow]
    simp [mul_comm]
  rw [h]

/-- Real coefficients computed locally produce precisely the lifted
Hamiltonian on the entire input register. -/
theorem generator_lift (a : Label T → ℝ) :
    FitDirection.generator (family T) a =
      lift (splitSites T) (FitDirection.generator (test T) a) := by
  change ∑ w, (a w : ℂ) • family T w =
    insertion (splitSites T) (∑ w, (a w:ℂ) • test T w)
  simp only [Complex.coe_smul, map_sum, map_smul]
  rfl

/-- The real synthesis map represents the same local tangent vector. -/
theorem synthesis_eq (ψ : State (Bits N)) (a : Label T → ℝ) :
    synthesis (family T) ψ a =
      tangent (splitSites T) ψ (FitDirection.generator (test T) a) := by
  rw [FitDirection.synthesis_eq, generator_lift]
  rfl

variable (ψ : State (Bits N)) (H : Matrix (T → Bool) (T → Bool) ℂ)
    (τ : ℝ) {X : Matrix (T → Bool) (T → Bool) ℂ}

/-- Coefficients from the local solver satisfy the real normal system
with a positive sign before the right-hand side of Eq. (14). -/
theorem normal (hx : X.IsHermitian) (r : ℝ) :
    let e := splitSites T
    let ρ := marginal T ψ
    let Δ := change e ψ (scaledTarget H τ ρ X) r
    let a := coefficients T (fit H τ ρ X)
    system (family T) ψ *ᵥ a = rhs (family T) ψ Δ := by
  intro e ρ Δ a
  have hr : ρ.PosSemidef := by
    dsimp only [ρ]
    rw [← domain_density]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hy := target_hermitian H τ ρ hx
  have ha : (fit H τ ρ X).IsHermitian := (solve_spec hr hy).1
  apply (normal_iff _ _ _ _).mpr
  intro w
  rw [synthesis_eq, expansion T ha]
  have he := stationary e ψ hy r (hermitian T w)
  rw [show density e ψ = ρ from domain_density T ψ] at he
  exact he

/-- Every solution of the real normal system gives exactly the same
tangent on this particular state, including solutions returned by a
minimum-norm coefficient solver. -/
theorem normal_action (hx : X.IsHermitian) (r : ℝ) {b : Label T → ℝ}
    (hb : system (family T) ψ *ᵥ b =
      rhs (family T) ψ (change (splitSites T) ψ (scaledTarget H τ (marginal T ψ) X) r)) :
    synthesis (family T) ψ b = tangent (splitSites T) ψ (fit H τ (marginal T ψ) X) := by
  let ρ := marginal T ψ
  let Δ := change (splitSites T) ψ (scaledTarget H τ ρ X) r
  let a := coefficients T (fit H τ ρ X)
  have ha : system (family T) ψ *ᵥ a = rhs (family T) ψ Δ := normal T ψ H τ hx r
  have he := RealFit.excess _ _ _ ha b
  have hm := (minimizer_iff _ _ _ b).mpr hb a
  have hz : ‖synthesis (family T) ψ b - synthesis (family T) ψ a‖ ^ 2 = 0 := by
    linarith only [he, hm, sq_nonneg ‖synthesis (family T) ψ b - synthesis (family T) ψ a‖]
  have hr : ρ.PosSemidef := by
    dsimp only [ρ]
    rw [← domain_density]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hi : (fit H τ ρ X).IsHermitian := (solve_spec hr (target_hermitian H τ ρ hx)).1
  rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz)), synthesis_eq, expansion T hi]

/-- One exact normal solution has a uniform Frobenius bound. This
retains enough information to compare against the minimum squared
coefficient norm via Pauli orthogonality. -/
theorem solve_bound (hψ : ‖ψ‖ = 1) (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2)
    (hx : X.IsHermitian) (hb : ‖X‖ ≤ Real.exp (1/2)) (r : ℝ) :
    let ρ := marginal T ψ
    let A := fit H τ ρ X
    let Δ := change (splitSites T) ψ (scaledTarget H τ ρ X) r
    A.IsHermitian ∧ spectralFrobenius A ≤ Real.sqrt ((2:ℝ)^T.card) * Real.exp 1 ∧
    system (family T) ψ *ᵥ coefficients T A = rhs (family T) ψ Δ := by
  have h := fit_bound (splitSites T) hψ hH ht hx hb
  rw [domain_density] at h
  exact ⟨h.1, by simpa using h.2, normal T ψ H τ hx r⟩

end PauliFit

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
