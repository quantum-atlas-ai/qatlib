/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.StateDynamics.CopyEvolution.GramReadout.ColumnPurification
public import Qatlib.Concepts.Dynamics.StateDynamics.CopyEvolution.SelfTomography.SelfTomographyOnGridOutputQuan
public import Qatlib.Concepts.Dynamics.StateDynamics.CopyEvolution.Discriminate.CopyExponentialPrecision

/-!
# Copy-assisted phase readout of a column Gram density

The Gram marginal can be used both as the system input and as the source of fresh copies.
The spectral event bound uses a Hermitian eigenbasis supplied by the positive Gram matrix
itself. For a specified diagonalization with grid-aligned eigenphases, the full output
is compared in trace norm to the mixture of grid-labeled eigenvectors, allowing repeated
labels. The parameter `n` counts fresh-copy steps per simulated query. Data access and
gate synthesis are outside the scope of the bounds.
-/

@[expose] public section

namespace Qatlib.Concepts.CopyEvolution.GramReadout

open Matrix
open Qatlib.Concepts.CopyEvolution.SelfTomography
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {r d M n : ℕ}

/-- A normalized Gram marginal has unit trace norm and Euclidean operator norm at most one. -/
theorem column_gram_norms (A : Matrix (Fin d) (Fin r) ℂ) (hA : A ≠ 0) :
    (columnGramDensity A).traceNorm = 1 ∧ ‖columnGramDensity A‖ ≤ 1 := by
  have hρ := column_gram_is_density A hA
  exact ⟨Qatlib.Concepts.CopyEvolution.Discriminate.density_traceNorm_eq_one _ hρ,
    Qatlib.Concepts.CopyEvolution.Discriminate.density_l2_opNorm_le_one _ hρ⟩

/-- The label law of actual copy QPE on the Gram marginal approximates the eigenvalue-weighted
phase kernel on every label event, with a common error bound independent of the event and data. -/
theorem column_gram_copy_qpe_spectral (A : Matrix (Fin d) (Fin r) ℂ) (hA : A ≠ 0)
    (hM : 2 ≤ M) (hn : 0 < n) :
    ∃ (V : Operator r) (eig : Fin r → ℝ),
      V ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
      columnGramDensity A = V * diagonal (fun i => (eig i : ℂ)) * Vᴴ ∧
      (∀ i, 0 ≤ eig i) ∧ (∑ i, eig i = 1) ∧
      ∀ E : Finset (Fin M),
        |(∑ z ∈ E, copyQPELabelMass r M (copyQPEOutput r M n (columnGramDensity A)) z) -
          (∑ i, eig i * (∑ z ∈ E, ‖qpeKernel M (-eig i / 2) z‖ ^ 2))| ≤
          8 * (M - 1 : ℕ) * Real.pi ^ 2 / (n : ℝ) := by
  let ρ := columnGramDensity A
  have hρ := column_gram_is_density A hA
  let U := hρ.1.1.eigenvectorUnitary
  have hs : ρ = (U : Operator r) * diagonal (fun i => (hρ.1.1.eigenvalues i : ℂ)) *
      (U : Operator r)ᴴ := by
    simpa only [U, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hρ.1.1.spectral_theorem
  have hsum : ∑ i, hρ.1.1.eigenvalues i = 1 := by
    have ht := hρ.2.symm.trans hρ.1.1.trace_eq_sum_eigenvalues
    simpa only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re, Complex.one_re]
      using congrArg Complex.re ht.symm
  refine ⟨U, hρ.1.1.eigenvalues, U.property, hs, hρ.1.eigenvalues_nonneg, hsum, ?_⟩
  exact copy_qpe_actual_spectral_label_event r M n hM hn ρ U _
    hρ U.property hs hρ.1.eigenvalues_nonneg

/-- For a unitary Gram diagonalization with specified on-grid labels, the actual copy QPE
output is positive with trace one and within the finite-copy trace norm bound of the exact
mixture of padded, labeled eigenvectors. -/
theorem column_gram_copy_qpe_on_grid (A : Matrix (Fin d) (Fin r) ℂ) (hA : A ≠ 0)
    (hM : 2 ≤ M) (hn : 0 < n)
    (V : Operator r) (eig : Fin r → ℝ) (z : Fin r → Fin M)
    (hV : V ∈ Matrix.unitaryGroup (Fin r) ℂ)
    (hs : columnGramDensity A = V * diagonal (fun i => (eig i : ℂ)) * Vᴴ)
    (hz : ∀ i, phaseDistance (-eig i / 2) ((z i).val / M) = 0) :
    let X := copyQPEOutput r M n (columnGramDensity A)
    X.PosSemidef ∧ X.trace = 1 ∧
      (X - ∑ i, (eig i : ℂ) • outerProduct
        (fun p : Fin M × (Bool × Fin r) =>
          if p.2.1 then 0 else if p.1 = z i then V p.2.2 i else 0)).traceNorm ≤
        8 * (M - 1 : ℕ) * Real.pi ^ 2 / (n : ℝ) := by
  have hM₀ : 0 < M := by omega
  have hideal : copyQPEIdealOutput r M (columnGramDensity A) =
      ∑ i, (eig i : ℂ) • outerProduct (fun p : Fin M × (Bool × Fin r) =>
        if p.2.1 then 0 else if p.1 = z i then V p.2.2 i else 0) := by
    rw [selfTomography_spectral_output r M hM₀ _ V eig hV hs]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    funext p
    have hphase : -eig i / 2 = ((z i).val : ℝ) / M +
        ((⌊-eig i / 2 - ((z i).val : ℝ) / M + 1/2⌋ : ℤ) : ℝ) := by
      have h := abs_eq_zero.mp (hz i)
      linarith
    rw [hphase, qpeKernel_int_add,
      (offgrid_phase_geometric_and_periodic M (((z i).val : ℝ) / M) p.1 hM₀).2.2 (z i)]
    by_cases hb : p.2.1 = true <;> simp [hb, Qatlib.Foundations.PureStateMath.Ket]
  simpa only [hideal] using
    copy_qpe_actual_program_state_error r M n hM hn _ (column_gram_is_density A hA)

end Qatlib.Concepts.CopyEvolution.GramReadout
