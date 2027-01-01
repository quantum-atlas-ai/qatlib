/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.ComputedFit
public import Qatlib.Papers.QImagTime19.MainResults.Resource.PauliNorm

@[expose] public section

/-!
# Local data for a minimum-norm QITE update

Compute the full real normal system from a local density matrix
and the normalized local prediction Y. The parallel real correction
in the displacement drops out of the right-hand side. For either
prediction in the QITE analysis, the selected solution has the same
action on the input as the bounded Hermitian fit and satisfies the
same operator norm bound, without any inverse spectral gap.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.LocalSystem

open Matrix
open scoped Matrix.Norms.L2Operator
open RealFit PauliTable LocalSupport LocalFilter LatticeSupport LocalSolver
open FitDirection

variable {N : ℕ} (T : Finset (Fin N))

/-- Entries of the real Gram matrix from the local input only. -/
def matrix (ρ : Matrix (T → Bool) (T → Bool) ℂ) : Matrix (Label T) (Label T) ℝ :=
  Matrix.of fun i j => 2 * (test T i * (test T j * ρ)).trace.re

/-- Corrected real right-hand side from the local data. -/
def target (ρ Y : Matrix (T → Bool) (T → Bool) ℂ) (i : Label T) : ℝ :=
  -2 * (test T i * (Y * ρ)).trace.im

/-- Compute the real coefficients by elimination on the local system. -/
def solution (ρ Y : Matrix (T → Bool) (T → Bool) ℂ) :=
  (ComputedFit.compute (matrix T ρ) (target T ρ Y)).value

variable (ψ : State (Bits N)) (Y : Matrix (T → Bool) (T → Bool) ℂ) (r : ℝ)

theorem matrix_eq : matrix T (marginal T ψ) = system (PauliFit.family T) ψ := by
  ext i j
  have he := paired (splitSites T) ψ (hermitian T i) (test T j)
  rw [domain_density] at he
  exact congrArg (fun z : ℂ => 2 * z.re) he.symm

theorem target_eq : target T (marginal T ψ) Y =
    rhs (PauliFit.family T) ψ (change (splitSites T) ψ Y r) := by
  funext i
  let e := splitSites T
  have he := paired e ψ (hermitian T i) Y
  have h₀ := paired e ψ (hermitian T i) 1
  have hp : applied e ψ 1 = ψ := by rw [applied_eq, lift_one, act_one]
  have hd : density e ψ = marginal T ψ := domain_density T ψ
  rw [hd] at he
  rw [hd,hp,one_mul] at h₀
  have hi : (test T i * marginal T ψ).trace.im = 0 := by
    have h := congrArg Complex.im (real_value T ψ i)
    exact h.symm.trans (Complex.ofReal_im _)
  change _ = -2 * (inner ℂ (applied e ψ (test T i)) ((r : ℂ) • ψ + applied e ψ Y)).im
  rw [inner_add_right, inner_smul_right, h₀, he, Complex.add_im, Complex.mul_im,
    Complex.ofReal_im, hi, mul_zero, zero_mul, add_zero, zero_add]
  rfl

/-- Using local data in the dense solver computes precisely the selected
minimum-norm optimizer of the joint-state loss. -/
theorem from_marginal : solution T (marginal T ψ) Y =
    ComputedFit.coefficients (PauliFit.family T) ψ (change (splitSites T) ψ Y r) := by
  rw [solution, matrix_eq, target_eq T ψ Y r]
  rfl

/-- Norm and action of the actual computed coefficients, for any
real parallel correction. -/
theorem certificate (H : Matrix (T → Bool) (T → Bool) ℂ) (τ : ℝ)
    {X : Matrix (T → Bool) (T → Bool) ℂ}
    (hψ : ‖ψ‖ = 1) (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2)
    (hx : X.IsHermitian) (hb : ‖X‖ ≤ Real.exp (1/2)) (a : ℝ) :
    let ρ := marginal T ψ
    let b := solution T ρ (scaledTarget H τ ρ X)
    let A := generator (test T) b
    let Δ := change (splitSites T) ψ (scaledTarget H τ ρ X) a
    system (PauliFit.family T) ψ *ᵥ b = rhs (PauliFit.family T) ψ Δ ∧
      A.IsHermitian ∧ ‖A‖ ≤ Real.sqrt ((2 : ℝ)^T.card) * Real.exp 1 ∧
      tangent (splitSites T) ψ A = tangent (splitSites T) ψ (fit H τ ρ X) := by
  intro ρ b A Δ
  have h := from_marginal T ψ (scaledTarget H τ ρ X) a
  have hsol : system (PauliFit.family T) ψ *ᵥ b = rhs (PauliFit.family T) ψ Δ := by
    unfold b ρ
    rw [h]
    exact ComputedFit.normal _ _ _
  obtain ⟨ha,hsize,he⟩ := PauliFit.solve_bound T ψ H τ hψ hH ht hx hb a
  refine ⟨hsol,generator_hermitian (hermitian T) b,?_,?_⟩
  · refine (PauliNorm.comparison T b ha ?_).trans hsize
    unfold b ρ
    rw [h]
    exact (ComputedFit.specification (solvable _ _ _)).2 _ he
  · rw [← PauliFit.synthesis_eq]
    exact PauliFit.normal_action T ψ H τ hx a hsol

end Qatlib.Papers.QImagTime19.MainResults.Resource.LocalSystem
