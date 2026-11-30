/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GibbsSampl26.MainResults.FullPauliPhysicalSource
public import Qatlib.Papers.GibbsSampl26.MainResults.GibbsSourceSpectral

@[expose] public section


/-! Strict consumers for the actual complete source in physical coordinates.

The literal Gram consumers retain `W/2`, all `3n` original unscaled proposals,
all ordered spectral transitions, and arbitrary complex physical inputs.
The fixtures force an actual complex Hermitian Hamiltonian, full degeneracy,
and the empty-register kernel edge case without target assumptions.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.GibbsSource.FormAlgebra
open Qatlib.Concepts.GibbsSource.CkgBounds
open Qatlib.Concepts.GibbsSource.SourceForms
open Qatlib.Papers.GibbsSampl26.MainResults
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

set_option warningAsError true
set_option autoImplicit false

namespace GibbsPhysicalSourceRegression

/-- The direct physical Gram is expanded all the way to its thermal factors. -/
example {n : ℕ} {H : Operator (fullPauliDim n)} (hH : H.IsHermitian)
    (β : ℝ) (kern : ℝ → ℝ) (X : Operator (fullPauliDim n)) :
    fullPauliPhysicalParentOp hH β kern X =
      ∑ P : FullPauliLabel n, ∑ a : FullCoord (fullPauliDim n),
        ∑ b : FullCoord (fullPauliDim n),
          ((ckgSourceWeight β (fullNu (fullPauliHamiltonianEigenvalues hH) a)
              (fullNu (fullPauliHamiltonianEigenvalues hH) b) *
              kern (fullNu (fullPauliHamiltonianEigenvalues hH) a -
                fullNu (fullPauliHamiltonianEigenvalues hH) b) / 2 : ℝ) : ℂ) •
            parentFactorAdj (hermGibbs H hH β) (fullPauliPhysicalTransition hH P a)
              (parentFactor (hermGibbs H hH β) (fullPauliPhysicalTransition hH P b) X) := by
  simp only [fullPauliPhysicalParentOp_eq, LinearMap.sum_apply,
    parentGramFamOp_apply, fullWeight]

/-- Kernel of the literal physical source, not only of a transported matrix. -/
example {n : ℕ} {H : Operator (fullPauliDim n)} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (fullPauliDim n)) :
    (∑ P : FullPauliLabel n, ∑ a : FullCoord (fullPauliDim n),
      ∑ b : FullCoord (fullPauliDim n),
        ((ckgSourceWeight β (fullNu (fullPauliHamiltonianEigenvalues hH) a)
          (fullNu (fullPauliHamiltonianEigenvalues hH) b) / 2 : ℝ) : ℂ) •
          parentFactorAdj (hermGibbs H hH β) (fullPauliPhysicalTransition hH P a)
            (parentFactor (hermGibbs H hH β) (fullPauliPhysicalTransition hH P b) X)) = 0 ↔
      ∃ c : ℂ, X = c • fullPauliPhysicalGibbsMatrix hH β := by
  simpa only [fullPauliPhysicalParentOp_eq, LinearMap.sum_apply,
    parentGramFamOp_apply, fullWeight, mul_one] using
    fullPauliPhysical_plain_kernel hH hβ X

/-- The arbitrary actual H and all complex physical inputs use the same gap. -/
example {n : ℕ} {H : Operator (fullPauliDim n)} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (fullPauliDim n)) :
    fullPauliSourcePlainGap hH β * hsVar (CFC.sqrt (hermGibbs H hH β)) X ≤
      ∑ P : FullPauliLabel n,
        (ckgSourcePlainForm β (hermGibbs H hH β)
          (fullNu (fullPauliHamiltonianEigenvalues hH))
          (fullPauliPhysicalTransition hH P) X).re :=
  fullPauliPhysical_plainGap_form hH hβ X

example {n : ℕ} {H : Operator (fullPauliDim n)} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (fullPauliDim n)) :
    fullPauliSourceDampedGap hH β * hsVar (CFC.sqrt (hermGibbs H hH β)) X ≤
      ∑ P : FullPauliLabel n,
        (ckgSourceDampedForm β (hermGibbs H hH β)
          (fullNu (fullPauliHamiltonianEigenvalues hH))
          (fullPauliPhysicalTransition hH P) X).re :=
  fullPauliPhysical_dampedGap_form hH hβ X

/-- No independent spectrum is supplied to this actual-H Bohr consumer. -/
example {n : ℕ} {H : Operator (fullPauliDim n)} (hH : H.IsHermitian)
    (P : FullPauliLabel n) (a : FullCoord (fullPauliDim n)) :
    H * fullPauliPhysicalTransition hH P a -
      fullPauliPhysicalTransition hH P a * H =
        (fullNu (fullPauliHamiltonianEigenvalues hH) a : ℂ) •
          fullPauliPhysicalTransition hH P a :=
  fullPauliPhysicalTransition_bohr hH P a

private def probeIndex (i : Fin 2) : Fin (fullPauliDim 1) :=
  ⟨i.val, by simpa only [fullPauliDim_eq_two_pow, pow_one] using! i.isLt⟩

private noncomputable def complexTransition : Operator (fullPauliDim 1) :=
  matUnit (probeIndex 0) (probeIndex 1) Complex.I

private noncomputable def complexHamiltonian : Operator (fullPauliDim 1) :=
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

/-- The fixed one-qubit H has a literal nonzero imaginary off-diagonal entry. -/
example : (complexHamiltonian (probeIndex 0) (probeIndex 1)).im = 1 := by
  norm_num [complexHamiltonian, complexTransition, probeIndex, Matrix.add_apply,
    Matrix.conjTranspose_apply, matUnit_apply, Matrix.diagonal_apply]

example : fullPhysicalHamiltonian
    (hermUnitary complexHamiltonian complexHamiltonian_hermitian)
    (fullPauliHamiltonianEigenvalues complexHamiltonian_hermitian) = complexHamiltonian :=
  fullPauliPhysicalHamiltonian_eq complexHamiltonian_hermitian

/-- Even the Y proposal is reconstructed in the original physical coordinates. -/
example :
    (∑ a : FullCoord (fullPauliDim 1),
      fullPauliPhysicalTransition complexHamiltonian_hermitian (0, 1) a) = fullPauliY 1 0 := by
  rw [fullPauliPhysicalTransition_sum, fullPauliFamily_y]

example (P : FullPauliLabel 1) (a : FullCoord (fullPauliDim 1)) :
    complexHamiltonian * fullPauliPhysicalTransition complexHamiltonian_hermitian P a -
      fullPauliPhysicalTransition complexHamiltonian_hermitian P a * complexHamiltonian =
        (fullNu (fullPauliHamiltonianEigenvalues complexHamiltonian_hermitian) a : ℂ) •
          fullPauliPhysicalTransition complexHamiltonian_hermitian P a :=
  fullPauliPhysicalTransition_bohr complexHamiltonian_hermitian P a

example {β : ℝ} (hβ : 0 < β) (X : Operator (fullPauliDim 1)) :
    fullPauliPhysicalParentOp complexHamiltonian_hermitian β (fun _ => 1) X = 0 ↔
      ∃ c : ℂ, X = c • fullPauliPhysicalGibbsMatrix complexHamiltonian_hermitian β :=
  fullPauliPhysical_plain_kernel complexHamiltonian_hermitian hβ X

example {β : ℝ} (hβ : 0 < β) (X : Operator (fullPauliDim 1)) :
    fullPauliPhysicalParentOp complexHamiltonian_hermitian β
      (fun ω => 2 * phaseKernel β ω) X = 0 ↔
      ∃ c : ℂ, X = c • fullPauliPhysicalGibbsMatrix complexHamiltonian_hermitian β :=
  fullPauliPhysical_damped_kernel (by norm_num) complexHamiltonian_hermitian hβ X

example {β : ℝ} (hβ : 0 < β) (X : Operator (fullPauliDim 1)) :
    fullPauliSourceDampedGap complexHamiltonian_hermitian β *
        hsVar (CFC.sqrt (hermGibbs complexHamiltonian complexHamiltonian_hermitian β)) X ≤
      ∑ P : FullPauliLabel 1,
        (ckgSourceDampedForm β (hermGibbs complexHamiltonian complexHamiltonian_hermitian β)
          (fullNu (fullPauliHamiltonianEigenvalues complexHamiltonian_hermitian))
          (fullPauliPhysicalTransition complexHamiltonian_hermitian P) X).re :=
  fullPauliPhysical_dampedGap_form complexHamiltonian_hermitian hβ X

private theorem zeroHermitian : (0 : Operator (fullPauliDim 2)).IsHermitian :=
  Matrix.isHermitian_zero

private theorem zeroSpectrum : fullPauliHamiltonianEigenvalues zeroHermitian = 0 :=
  zeroHermitian.eigenvalues_eq_zero_iff.mpr rfl

/-- All sixteen transition labels survive in the fully degenerate physical fixture. -/
example (a : FullCoord (fullPauliDim 2)) :
    fullNu (fullPauliHamiltonianEigenvalues zeroHermitian) a = 0 := by
  rw [zeroSpectrum]
  exact sub_self 0

example (β : ℝ) :
    fullPauliPhysicalParentOp zeroHermitian β (fun _ => 1) =
      fullPauliPhysicalParentOp zeroHermitian β (fun ω => 2 * phaseKernel β ω) := by
  have hw : fullWeight (0 : Fin (fullPauliDim 2) → ℝ) β (fun _ => 1) =
      fullWeight 0 β (fun ω => 2 * phaseKernel β ω) := by
    funext a b
    simp only [fullWeight, fullNu, Pi.zero_apply, sub_self, phaseKernel_self]
    ring
  simp only [fullPauliPhysicalParentOp_eq, zeroSpectrum, hw]

example {β : ℝ} (hβ : 0 < β) (X : Operator (fullPauliDim 2)) :
    fullPauliPhysicalParentOp zeroHermitian β (fun ω => 2 * phaseKernel β ω) X = 0 ↔
      ∃ c : ℂ, X = c • fullPauliPhysicalGibbsMatrix zeroHermitian β :=
  fullPauliPhysical_damped_kernel (by norm_num) zeroHermitian hβ X

/-- Empty-register kernel coverage does not assert a positive physical gap. -/
example {β : ℝ} (hβ : 0 < β) (X : Operator (fullPauliDim 0)) :
    fullPauliPhysicalParentOp (Matrix.isHermitian_zero (n := Fin (fullPauliDim 0))
      (α := ℂ)) β (fun _ => 1) X = 0 ↔
      ∃ c : ℂ, X = c • fullPauliPhysicalGibbsMatrix Matrix.isHermitian_zero β :=
  fullPauliPhysical_plain_kernel Matrix.isHermitian_zero hβ X

/-- The bounds are attained by unit physical eigenoperators in the actual Gibbs complement. -/
example {n : ℕ} (hn : 0 < n) {H : Operator (fullPauliDim n)}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    ∃ X : Operator (fullPauliDim n),
      (hsInner X X).re = 1 ∧ hsInner (fullPauliPhysicalGibbsMatrix hH β) X = 0 ∧
        fullPauliPhysicalParentOp hH β (fun _ => 1) X =
          (fullPauliSourcePlainGap hH β : ℂ) • X :=
  (fullPauliPhysical_gap_eigenvectors hn hH hβ).1

example {β : ℝ} (hβ : 0 < β) :
    ∃ X : Operator (fullPauliDim 1),
      (hsInner X X).re = 1 ∧
        hsInner (fullPauliPhysicalGibbsMatrix complexHamiltonian_hermitian β) X = 0 ∧
        fullPauliPhysicalParentOp complexHamiltonian_hermitian β
          (fun ω => 2 * phaseKernel β ω) X =
            (fullPauliSourceDampedGap complexHamiltonian_hermitian β : ℂ) • X :=
  (fullPauliPhysical_gap_eigenvectors (by norm_num) complexHamiltonian_hermitian hβ).2

end GibbsPhysicalSourceRegression
