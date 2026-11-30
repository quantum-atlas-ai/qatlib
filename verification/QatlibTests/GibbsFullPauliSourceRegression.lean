/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSource

@[expose] public section


/-! Strict consumers for the actual arbitrary-size complete Pauli source.

The first consumer uses the literal complete `W/2` matrix. The two physical
fixtures then force the fully degenerate frequency case and an actual
Hamiltonian with nonzero imaginary entries and automatically selected spectrum.
No scalar-commutant, target kernel, target gap, or external spectral-data
premise is supplied in these consumers.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.GibbsSource.FormAlgebra
open Qatlib.Concepts.GibbsSource.CkgBounds
open Qatlib.Concepts.GibbsSource.SourceForms
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

set_option warningAsError true
set_option autoImplicit false

namespace GibbsFullPauliSourceRegression

/-- Literal full source weight, physical half, complex adjoint, and every
transition of all actual `3n` proposals. -/
example {n : ℕ} {H : Operator (fullPauliDim n)} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (z : FullCoord (fullPauliDim n) → ℂ) :
    (∑ P : FullPauliLabel n, ∑ a : FullCoord (fullPauliDim n),
      ∑ b : FullCoord (fullPauliDim n),
        ((ckgSourceWeight β (fullNu (fullPauliHamiltonianEigenvalues hH) a)
          (fullNu (fullPauliHamiltonianEigenvalues hH) b) / 2 : ℝ) : ℂ) •
          ((fullFactorMatrix (fullPauliHamiltonianEigenvalues hH) β
            (fullPauliHamiltonianFamily hH P) a)ᴴ *
            fullFactorMatrix (fullPauliHamiltonianEigenvalues hH) β
              (fullPauliHamiltonianFamily hH P) b)) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • fullGibbsVector (fullPauliHamiltonianEigenvalues hH) β := by
  simpa only [fullPauliSourceMatrix, fullGramMatrix, fullWeight, mul_one,
    fullPauliSourceGibbsVector] using fullPauliSource_plain_kernel hH hβ z

/-- Arbitrary actual Hamiltonian and arbitrary positive size, with no
external eigenbasis or spectral-gap hypothesis. -/
example {n : ℕ} (hn : 0 < n) {H : Operator (fullPauliDim n)}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    0 < fullPauliSourcePlainGap hH β ∧
      fullPauliSourcePlainGap hH β ≤ fullPauliSourceDampedGap hH β :=
  fullPauliSource_gap_comparison hn hH hβ

/-- The same gap is used with the normalized Gibbs square root and all
actual source forms. It is not rescaled by the proposal count. -/
example {n : ℕ} {H : Operator (fullPauliDim n)} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (fullPauliDim n)) :
    fullPauliSourceDampedGap hH β *
        hsVar (CFC.sqrt (gibbsDiag (fullPauliHamiltonianEigenvalues hH) β)) X ≤
      ∑ P : FullPauliLabel n,
        (ckgSourceDampedForm β (gibbsDiag (fullPauliHamiltonianEigenvalues hH) β)
          (fullNu (fullPauliHamiltonianEigenvalues hH))
          (fullTransition (fullPauliHamiltonianFamily hH P)) X).re :=
  fullPauliSource_dampedGap_form hH hβ X

private theorem zeroHermitian : (0 : Operator (fullPauliDim 2)).IsHermitian :=
  Matrix.isHermitian_zero

private theorem zeroSpectrum : fullPauliHamiltonianEigenvalues zeroHermitian = 0 :=
  zeroHermitian.eigenvalues_eq_zero_iff.mpr rfl

/-- All sixteen matrix-unit transitions have the same Bohr frequency. -/
example (a : FullCoord (fullPauliDim 2)) :
    fullNu (fullPauliHamiltonianEigenvalues zeroHermitian) a = 0 := by
  rw [zeroSpectrum]
  exact sub_self 0

/-- The actual complete six-Pauli parents agree for the completely
degenerate Hamiltonian, including the physical factor of two in damping. -/
private theorem zeroParents_equal (β : ℝ) :
    fullPauliSourceMatrix zeroHermitian β (fun _ => 1) =
      fullPauliSourceMatrix zeroHermitian β (fun ω => 2 * phaseKernel β ω) := by
  unfold fullPauliSourceMatrix
  rw [zeroSpectrum]
  norm_num [fullGramMatrix, fullWeight, fullNu, phaseKernel_self]

example {β : ℝ} (hβ : 0 < β) :
    0 < fullPauliSourcePlainGap zeroHermitian β ∧
      fullPauliSourcePlainGap zeroHermitian β = fullPauliSourceDampedGap zeroHermitian β := by
  refine ⟨(fullPauliSource_gap_comparison (by norm_num) zeroHermitian hβ).1, ?_⟩
  change fullRayleighGap (fullPauliSourceMatrix zeroHermitian β (fun _ => 1))
      (fullPauliSourceGibbsVector zeroHermitian β) =
    fullRayleighGap (fullPauliSourceMatrix zeroHermitian β (fun ω => 2 * phaseKernel β ω))
      (fullPauliSourceGibbsVector zeroHermitian β)
  rw [zeroParents_equal]

example {β : ℝ} (hβ : 0 < β) (z : FullCoord (fullPauliDim 2) → ℂ) :
    fullPauliSourceMatrix zeroHermitian β (fun ω => 2 * phaseKernel β ω) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • fullPauliSourceGibbsVector zeroHermitian β :=
  fullPauliSource_damped_kernel (by norm_num) zeroHermitian hβ z

/-- The empty register is allowed for the kernel claim; no positive-gap
claim is made for its empty Gibbs-orthogonal unit sphere. -/
example {β : ℝ} (hβ : 0 < β) (z : FullCoord (fullPauliDim 0) → ℂ) :
    fullPauliSourceMatrix (Matrix.isHermitian_zero (n := Fin (fullPauliDim 0))
      (α := ℂ)) β (fun _ => 1) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • fullPauliSourceGibbsVector Matrix.isHermitian_zero β :=
  fullPauliSource_plain_kernel Matrix.isHermitian_zero hβ z

private def probeIndex (i : Fin 4) : Fin (fullPauliDim 2) :=
  ⟨i.val, by simpa only [fullPauliDim_eq_two_pow] using! i.isLt⟩

private noncomputable def complexTransition : Operator (fullPauliDim 2) :=
  matUnit (probeIndex 0) (probeIndex 3) Complex.I +
    matUnit (probeIndex 1) (probeIndex 2) (1 + Complex.I)

private noncomputable def complexHamiltonian : Operator (fullPauliDim 2) :=
  complexTransition + complexTransitionᴴ + Matrix.diagonal (fun i => (i.val : ℂ))

private theorem complexHamiltonian_hermitian : complexHamiltonian.IsHermitian := by
  unfold complexHamiltonian
  apply Matrix.IsHermitian.add
  · change (complexTransition + complexTransitionᴴ)ᴴ = complexTransition + complexTransitionᴴ
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  · apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    change star (i.val : ℂ) = (i.val : ℂ)
    exact star_natCast i.val

/-- This fixture has a literal nonzero imaginary off-diagonal entry. -/
example : (complexHamiltonian (probeIndex 0) (probeIndex 3)).im = 1 := by
  norm_num [complexHamiltonian, complexTransition, probeIndex, Matrix.add_apply,
    Matrix.conjTranspose_apply, matUnit_apply, Matrix.diagonal_apply]

/-- Its selected energy data reconstruct the same complex physical input. -/
example : complexHamiltonian =
    (hermUnitary complexHamiltonian complexHamiltonian_hermitian) *
      Matrix.diagonal (fun i =>
        (fullPauliHamiltonianEigenvalues complexHamiltonian_hermitian i : ℂ)) *
      (hermUnitary complexHamiltonian complexHamiltonian_hermitian)ᴴ :=
  fullPauliHamiltonian_reconstruct complexHamiltonian_hermitian

/-- The actual local Pauli proposals reconstruct under that same basis. -/
example (P : FullPauliLabel 2) :
    hermUnitary complexHamiltonian complexHamiltonian_hermitian *
      fullPauliHamiltonianFamily complexHamiltonian_hermitian P *
      (hermUnitary complexHamiltonian complexHamiltonian_hermitian)ᴴ =
      fullPauliFamily 2 P :=
  fullPauliHamiltonianFamily_reconstruct complexHamiltonian_hermitian P

example {β : ℝ} (hβ : 0 < β) (z : FullCoord (fullPauliDim 2) → ℂ) :
    fullPauliSourceMatrix complexHamiltonian_hermitian β (fun _ => 1) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • fullPauliSourceGibbsVector complexHamiltonian_hermitian β :=
  fullPauliSource_plain_kernel complexHamiltonian_hermitian hβ z

example {β : ℝ} (hβ : 0 < β) :
    0 < fullPauliSourcePlainGap complexHamiltonian_hermitian β ∧
      fullPauliSourcePlainGap complexHamiltonian_hermitian β ≤
        fullPauliSourceDampedGap complexHamiltonian_hermitian β :=
  fullPauliSource_gap_comparison (by norm_num) complexHamiltonian_hermitian hβ

example {β : ℝ} (hβ : 0 < β) :
    ∃ z ∈ fullUnitOrthogonal (fullPauliSourceGibbsVector complexHamiltonian_hermitian β),
      fullPauliSourceMatrix complexHamiltonian_hermitian β
        (fun ω => 2 * phaseKernel β ω) *ᵥ z =
          (fullPauliSourceDampedGap complexHamiltonian_hermitian β : ℂ) • z :=
  (fullPauliSource_gap_eigenvectors (by norm_num) complexHamiltonian_hermitian hβ).2

end GibbsFullPauliSourceRegression
