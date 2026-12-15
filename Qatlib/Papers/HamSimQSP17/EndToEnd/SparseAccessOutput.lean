/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamSimQSP17.EndToEnd.CountedSingleOutput
public import Qatlib.Concepts.Linear.Transforms.QsvtCore.PhaseExistence.SparseAccessConstruction

@[expose] public section

/-!
# A counted QSP output from square sparse-access data

Equations (12)–(15) of [LowChuang2017] link a sparse Hamiltonian's normalized
signal to physical time evolution. In the sparse-access construction, row and
column embeddings occupy opposite address registers. When the slot counts
agree, an address swap identifies the embeddings and gives the common-frame
encoding required by the signal word. The same word provides both the output
error and the controlled signal call and fixed macro-gate counts.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.JacobiAnger
open Qatlib.Concepts.QsvtCore.PhaseExistence
open Qatlib.Papers.HamSimQSP17.EndToEnd

namespace Qatlib.Papers.HamSimQSP17.EndToEnd

variable {I : Type} {d : ℕ}

/-- Exchange the equal padded address registers and preserve the amplitude flag. -/
def swapSparseAddresses (x : SparseWorkspace I I d d) : SparseWorkspace I I d d :=
  (x.2.1, x.1, x.2.2)

private theorem swap_sparse_involutive :
    Function.Involutive (swapSparseAddresses (I := I) (d := d)) := fun _ => rfl

variable [Fintype I] [DecidableEq I]

/-- The original right embedding, used on both sides after changing the left address order. -/
noncomputable def squareSparseFrame (hd : 0 < d) :
    Matrix (SparseWorkspace I I d d) I ℂ :=
  rightFrame (rowScratch I d hd)

/-- The sparse-access signal unitary with output addresses in the input register order. -/
noncomputable def squareSparseSignal (D : SparseAccess I I d d) (hd : 0 < d) :
    Matrix (SparseWorkspace I I d d) (SparseWorkspace I I d d) ℂ :=
  permMatrix swapSparseAddresses * sparseOperator D (colScratch I d hd) (rowScratch I d hd)

private theorem swap_right_frame (hd : 0 < d) :
    permMatrix (swapSparseAddresses (I := I) (d := d)) * squareSparseFrame (I := I) hd =
      leftFrame (colScratch I d hd) := by
  ext x i
  let v : SparseWorkspace I I d d := (.inl i, rowScratch I d hd, false)
  simp only [Matrix.mul_apply, squareSparseFrame, rightFrame, Matrix.of_apply]
  rw [Finset.sum_eq_single v]
  · simp only [v, permMatrix, swapSparseAddresses, leftFrame, colScratch, rowScratch,
      ite_true, mul_one, Matrix.of_apply]
  · intro y _ hy
    simp only [v, ite_eq_right hy, mul_zero]
  · simp

/-- Positive square sparse-access data encodes the normalized matrix with one common frame. -/
theorem square_sparse_encoding (D : SparseAccess I I d d) (hD : SparseAccessLegal D) (hd : 0 < d) :
    ProjectedUnitaryEncoding D.encoded (squareSparseSignal D hd)
      (squareSparseFrame hd) (squareSparseFrame hd) := by
  let R := squareSparseFrame (I := I) hd
  let L := leftFrame (I := I) (O := I) (sr := d) (sc := d) (colScratch I d hd)
  let S := permMatrix (swapSparseAddresses (I := I) (d := d))
  let U := sparseOperator D (colScratch I d hd) (rowScratch I d hd)
  have h := sparseProjectedUnitaryEncoding D hD (colScratch I d hd) (rowScratch I d hd) hd hd
  have hS : S ∈ Matrix.unitaryGroup _ ℂ := permMatrix_unitary swap_sparse_involutive
  have hSR : Sᴴ * R = L := by
    change (permMatrix swapSparseAddresses)ᴴ * squareSparseFrame hd = _
    rw [permMatrix_conjTranspose swap_sparse_involutive]
    exact swap_right_frame hd
  change ProjectedUnitaryEncoding D.encoded (S * U) R R
  refine ⟨(Matrix.unitaryGroup _ ℂ).mul_mem hS h.unitary,
    h.right_isometry, h.right_isometry, ?_⟩
  calc
    compress R (S*U) R = compress (Sᴴ*R) U R := by
      simp only [compress, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = D.encoded := by rw [hSR]; exact h.encoded

private theorem square_sparse_normalization (D : SparseAccess I I d d) :
    D.encoded = ((d : ℂ)⁻¹) • D.matrix := by
  have h : sparseAlphaComplex d d = (d : ℂ) := by
    rw [sparseAlphaComplex_eq, sparseAlpha, Real.mul_self_sqrt (by positivity)]
    norm_cast
  ext i j
  simp [SparseAccess.encoded, SparseAccess.matrix, h, div_eq_mul_inv, mul_comm]

/-- Scaling the simulation time by the common slot count restores the unnormalized Hamiltonian. -/
theorem square_sparse_physical_time (D : SparseAccess I I d d) (hd : 0 < d) (t : ℚ) :
    hamiltonianEvolution D.encoded (((d : ℚ)*t : ℚ) : ℝ) =
      hamiltonianEvolution D.matrix (t : ℝ) := by
  rw [square_sparse_normalization, hamiltonianEvolution, hamiltonianEvolution, smul_smul]
  push_cast
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  congr 2
  field_simp

/-- Run the counted QSP word directly from legal square sparse-access data. The projected
unitary is derived from the data and the physical time is unscaled in the target. For a
unitary signal implementation with norm error δ, the output error is at most the dyadic cutoff
error plus one charge of δ per actual controlled signal call. -/
theorem square_sparse_qsp_output
    (D : SparseAccess I I d d) (hD : SparseAccessLegal D) (hd : 0 < d)
    (hH : D.matrix.IsHermitian) (t : ℚ) (k : ℕ) (δ : ℝ)
    (V : Matrix (SparseWorkspace I I d d) (SparseWorkspace I I d d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup _ ℂ) (hδ : 0 ≤ δ) (hVU : ‖V - squareSparseSignal D hd‖ ≤ δ) :
    let τ := (d : ℚ)*t
    let F := squareSparseFrame (I := I) hd
    let cs := computedSignalWord F τ k
    let r := computedSignalSegments τ
    let n := computedSignalCutoff τ k
    let R := scaleEightFrame (hamiltonianFrame F)
    let O := TensorGate (1 : Matrix Bool Bool ℂ) (controlOracle (parallelOracle (J := Bool) V))
    WellFormedAdjointCircuit cs ∧
    adjointQueryCount cs = r*(27*(4*n+1)) ∧
    adjointGateCount cs = r*(27*(4*n+6)+79) ∧
    ∀ ψ : QState I,
      ‖toEuclidean_fromVec (evaluate O cs *ᵥ (R *ᵥ ψ) -
        R *ᵥ (hamiltonianEvolution D.matrix (t : ℝ) *ᵥ ψ))‖ ≤
      ((1/2 : ℝ)^k + (adjointQueryCount cs : ℝ)*δ) * ‖toEuclidean_fromVec ψ‖ := by
  dsimp only
  let τ := (d : ℚ)*t
  let U := squareSparseSignal D hd
  let F := squareSparseFrame (I := I) hd
  have hA : D.encoded.IsHermitian := by
    change D.encodedᴴ = D.encoded
    rw [square_sparse_normalization, Matrix.conjTranspose_smul, hH.eq]
    simp
  have henc := square_sparse_encoding D hD hd
  obtain ⟨hwf, hq, hg, _⟩ :=
    computed_signal_full_segmented_program_and_cost (SparseWorkspace I I d d) I D.encoded U F τ k hA henc
  refine ⟨hwf, hq, hg, ?_⟩
  intro ψ
  have h := computedSignal_singleOutput_bound τ k δ hA henc hV hδ hVU ψ
  rw [square_sparse_physical_time D hd t] at h
  change _ ≤ ((1/2 : ℝ)^k + (adjointQueryCount (computedSignalWord F τ k) : ℝ)*δ) * _
  rw [hq]
  push_cast
  exact h

end Qatlib.Papers.HamSimQSP17.EndToEnd
