/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FittedStep
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Pauli normal solutions and the actual finite pulse

The measured quantities of Eq. (5) specify a complex equation. The
Hermitian least-squares problem only uses its real symmetrization.
The finite displacement rule uses the corrected normal equation of
Eqs. (8)–(14). The pulse comparison below accepts any real solution
with the displayed norm bound, including one selected by a separate
linear solver.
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
open Qatlib.Foundations.PureStateMath (HamiltonianEvolution hamiltonianEvolution_unitary)

/-- Vector supplied to the real normal system. A local Pauli moment
table suffices for the matrix part and the parallel correction. -/
def target (rule : FitRule) (H : Matrix (T → Bool) (T → Bool) ℂ) (τ : ℝ)
    (ψ : State (Bits N)) : State (Bits N) :=
  let ρ := marginal T ψ
  change (splitSites T) ψ (scaledTarget H τ ρ (rule.input H τ)) (parallelTerm H τ ρ)

/-- Coefficients chosen by the bounded local solution. They depend on
the domain density alone once the Hamiltonian and step size are fixed. -/
def solution (rule : FitRule) (H : Matrix (T → Bool) (T → Bool) ℂ) (τ : ℝ)
    (ρ : Matrix (T → Bool) (T → Bool) ℂ) : Label T → ℝ :=
  coefficients T (fit H τ ρ (rule.input H τ))

/-- The first rule is exactly the normalized displacement in Eq. (8). -/
theorem finite_target (H : Matrix (T → Bool) (T → Bool) ℂ) (τ : ℝ)
    (ψ : State (Bits N)) :
    target T .finite H τ ψ = FitDirection.displacement ψ (lift (splitSites T) H) τ := by
  rw [displacement_eq, domain_density]
  rfl

/-- In the linear rule the normal right-hand side is twice the real
part of the complex right-hand side in Eq. (5). -/
theorem linear_rhs (H : Matrix (T → Bool) (T → Bool) ℂ) (τ : ℝ)
    (ψ : State (Bits N)) (w : Label T) :
    let G := lift (splitSites T) H
    rhs (family T) ψ (target T .linear H τ ψ) w =
      2 * (FitDirection.mainRhs (family T) ψ G (weight G τ ψ) w).re := by
  have h := FitDirection.first_order_rhs (family T) ψ (lift (splitSites T) H)
    (weight (lift (splitSites T) H) τ ψ) (parallelTerm H τ (marginal T ψ))
    (i := w) (by rw [family, Matrix.IsHermitian, lift_adjoint, (hermitian T w).eq])
  rw [first_order_eq, domain_density] at h
  exact h

variable {ψ : State (Bits N)} {H : Matrix (T → Bool) (T → Bool) ℂ} {τ β : ℝ} {n : ℕ}

/-- Exact real least-squares minimizer, normal system and generator
bound for each rule on the actual physical sites. -/
theorem solution_spec (rule : FitRule) (hψ : ‖ψ‖ = 1) (hh : H.IsHermitian)
    (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) :
    let P := family T
    let a := solution T rule H τ (marginal T ψ)
    let Δ := target T rule H τ ψ
    system P ψ *ᵥ a = rhs P ψ Δ ∧
    ‖FitDirection.generator (test T) a‖ ≤ Real.sqrt ((2:ℝ)^T.card) * Real.exp 1 ∧
    ∀ b, loss P ψ Δ a ≤ loss P ψ Δ b := by
  intro P a Δ
  have h := solve_bound T ψ H τ hψ hH ht (rule.input_hermitian hh τ)
    (rule.input_bound hH ht) (parallelTerm H τ (marginal T ψ))
  refine ⟨h.2.2, ?_, (minimizer_iff _ _ _ _).mpr h.2.2⟩
  dsimp only [a, solution]
  rw [expansion T h.1]
  exact (spectral_operator_norm_le_frobenius _).trans h.2.1

/-- For the first-order choice the actual coefficients solve precisely
the real part of Eq. (5). No vanishing imaginary residual is asserted. -/
theorem linear_equation (hh : H.IsHermitian) (τ : ℝ) (ψ : State (Bits N)) (w : Label T) :
    let a := solution T .linear H τ (marginal T ψ)
    let G := lift (splitSites T) H
    ((gram (family T) ψ *ᵥ (fun j => (a j:ℂ))) w).re =
      (FitDirection.mainRhs (family T) ψ G (weight G τ ψ) w).re := by
  intro a G
  have h : system (family T) ψ *ᵥ a = rhs (family T) ψ (target T .linear H τ ψ) :=
    normal T ψ H τ hh.neg (parallelTerm H τ (marginal T ψ))
  have he := FitDirection.system_action (family T) ψ a w
  rw [h, linear_rhs] at he
  dsimp only [G]
  linarith only [he]

/-- A normal solution with controlled generator norm gives a genuine
unitary pulse. The comparison is against the original domain optimizer
on the same input as the normal system. -/
theorem step (rule : FitRule) (hψ : ‖ψ‖ = 1) (hh : H.IsHermitian) (hH : ‖H‖ ≤ 1)
    (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2*β ≤ n) {b : Label T → ℝ}
    (hs : system (family T) ψ *ᵥ b = rhs (family T) ψ (target T rule H (β/n) ψ))
    (hb : ‖FitDirection.generator (test T) b‖ ≤ Real.sqrt ((2:ℝ)^T.card) * Real.exp 1) :
    let τ := β / n
    let A := FitDirection.generator (test T) b
    let U := lift (splitSites T) (HamiltonianEvolution A τ)
    let φ := imaginaryStep (lift (splitSites T) H) τ ψ
    A.IsHermitian ∧ LocalUnitary (splitSites T) U ∧ U ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
      ‖φ - act U ψ‖ ≤ ‖φ - act (update T H τ (marginal T ψ)) ψ‖ +
        rule.rate (2 ^ T.card) * τ^2 := by
  intro τ A U φ
  have ha : A.IsHermitian := FitDirection.generator_hermitian (hermitian T) b
  have hu := hamiltonianEvolution_unitary ha τ
  refine ⟨ha, ⟨_, hu, rfl⟩, lift_unitary _ hu, ?_⟩
  have he := normal_action T ψ H τ (rule.input_hermitian hh τ)
    (parallelTerm H τ (marginal T ψ)) hs
  rw [synthesis_eq, ← domain_density] at he
  have h := fitted_step rule (splitSites T) hψ hh hH hβ hn ht ha (by simpa using hb) he
  simpa only [domain_density, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using! h

end PauliFit

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
