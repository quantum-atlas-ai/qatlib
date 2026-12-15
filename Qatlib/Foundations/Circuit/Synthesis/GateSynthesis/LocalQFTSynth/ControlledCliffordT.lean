/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Controlled gate words and clean auxiliary sectors

The finite instruction templates are Hadamard, swap, and the three Clifford–T letters
controlled on the conjunction of two data bits and applied to one auxiliary qubit. Equal
controls mean a single control. In the active block the special unitary
`diag(exp(iθ), exp(-iθ))` puts the desired phase on the clean sector. Approximating that
block controls both the phase-sensitive error and the leakage into the dirty sector.
-/

@[expose] public section

namespace Qatlib.Foundations.GateSynthesis.LocalQFTSynth

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open scoped Matrix.Norms.L2Operator

/-- Computational basis of the data register and one auxiliary qubit. -/
abbrev Padded (w : ℕ) := Fin 2 × Reg w

/-- Instructions over the fixed local templates. Wire positions are the only operands
besides the finite choice of Clifford–T letter. The target of a controlled letter is
always the auxiliary wire. -/
inductive PaddedLetter (w : ℕ) where
  | hadamard : Fin w → PaddedLetter w
  | swap : Fin w → Fin w → PaddedLetter w
  | controlled : Fin w → Fin w → Fin 3 → PaddedLetter w
  deriving DecidableEq, Repr

/-- A data operator acting identically in each auxiliary sector. -/
noncomputable def onData {w : ℕ} (A : Matrix (Reg w) (Reg w) ℂ) :
    Matrix (Padded w) (Padded w) ℂ :=
  blockDiagonal (fun _ : Fin 2 => A) |>.submatrix Prod.swap Prod.swap

/-- Apply a two-dimensional operator to the auxiliary wire when both control bits are set. -/
noncomputable def onControls {w : ℕ} (a c : Fin w) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Padded w) (Padded w) ℂ :=
  blockDiagonal fun z => if z a && z c then U else 1

/-- No letters of the fixed instruction language carry oracle operands. -/
def oracleCalls {w : ℕ} (_word : List (PaddedLetter w)) : ℕ := 0

/-- Insertion of the data register into auxiliary basis sector `b`. In particular,
`insertAux 0` embeds the full clean-input subspace. -/
noncomputable def insertAux {w : ℕ} (b : Fin 2) : Matrix (Padded w) (Reg w) ℂ :=
  fun p z => if p = (b, z) then 1 else 0

/-- Identify the auxiliary index with the final bit of the public padded register. -/
def paddedRegEquiv (w : ℕ) : Padded w ≃ Reg (w + 1) :=
  (Equiv.prodCongr finTwoEquiv (Equiv.refl (Reg w))).trans (Fin.snocEquiv fun _ => Bool)

/-- Inserting and then extracting a basis sector gives the identity in that sector and
zero between the distinct sectors. -/
theorem insertAux_adjoint_mul {w : ℕ} (a b : Fin 2) :
    (insertAux (w := w) a)ᴴ * insertAux (w := w) b =
      (if a = b then 1 else 0 : Matrix (Reg w) (Reg w) ℂ) := by
  classical
  ext x y
  simp only [mul_apply, conjTranspose_apply, insertAux]
  by_cases hab : a = b
  · subst b
    simp [mul_ite, Matrix.one_apply, eq_comm]
  · simp [mul_ite, hab, Ne.symm hab]

/-- A basis-sector insertion is a contraction for the Euclidean operator norm. -/
theorem norm_insertAux_le {w : ℕ} (b : Fin 2) : ‖insertAux (w := w) b‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (insertAux (w := w) b)
  rw [insertAux_adjoint_mul, ite_eq_left rfl] at h
  rw [show ‖(1 : Matrix (Reg w) (Reg w) ℂ)‖ = 1 by
    rw [← diagonal_one, Matrix.l2_opNorm_diagonal]
    simp] at h
  nlinarith [norm_nonneg (insertAux (w := w) b)]

/-- A matrix acting only on the data commutes with auxiliary-sector insertion. -/
theorem onData_mul_insertAux {w : ℕ} (A : Matrix (Reg w) (Reg w) ℂ) (b : Fin 2) :
    onData A * insertAux b = insertAux b * A := by
  classical
  ext ⟨i, x⟩ y
  by_cases hi : i = b
  · subst i
    simp [onData, mul_apply, insertAux, mul_ite, ite_mul, blockDiagonal_apply, Finset.sum_ite_eq]
  · simp [onData, mul_apply, insertAux, mul_ite, blockDiagonal_apply, hi]

/-- An auxiliary operator controlled on the same data bits multiplies block by block. -/
theorem onControls_mul {w : ℕ} (a c : Fin w) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    onControls a c (A * B) = onControls a c A * onControls a c B := by
  rw [onControls, onControls, onControls, ← blockDiagonal_mul]
  congr 1
  funext z
  split <;> simp_all

/-- Controlling the identity gives the identity on the padded register. -/
theorem onControls_one {w : ℕ} (a c : Fin w) : onControls a c 1 = 1 := by
  simp only [onControls, ite_self]
  exact blockDiagonal_one

/-- Adding an untouched auxiliary wire preserves unitarity. -/
theorem onData_mem_unitary {w : ℕ} {A : Matrix (Reg w) (Reg w) ℂ}
    (hA : A ∈ unitary (Matrix (Reg w) (Reg w) ℂ)) :
    onData A ∈ unitary (Matrix (Padded w) (Padded w) ℂ) := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hA ⊢
  let e : Padded w ≃ Reg w × Fin 2 := Equiv.prodComm _ _
  have hstar : (onData A)ᴴ = onData Aᴴ := by
    ext ⟨i, x⟩ ⟨j, y⟩
    by_cases hij : i = j
    · subst j
      simp [onData, conjTranspose_apply, blockDiagonal_apply]
    · simp [onData, conjTranspose_apply, blockDiagonal_apply, hij, Ne.symm hij]
  rw [hstar]
  change (blockDiagonal (fun _ : Fin 2 => A)).submatrix e e *
    (blockDiagonal (fun _ : Fin 2 => Aᴴ)).submatrix e e = 1
  rw [Matrix.submatrix_mul_equiv, ← blockDiagonal_mul]
  simp_rw [hA]
  rw [show blockDiagonal (fun _ : Fin 2 => (1 : Matrix (Reg w) (Reg w) ℂ)) = 1
    from blockDiagonal_one, Matrix.submatrix_one_equiv]

/-- Controlling a unitary auxiliary operator preserves unitarity. -/
theorem onControls_mem_unitary {w : ℕ} (a c : Fin w) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
    onControls a c A ∈ unitary (Matrix (Padded w) (Padded w) ℂ) := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hA ⊢
  have hstar : (onControls a c A)ᴴ = onControls a c Aᴴ := by
    simp only [onControls, blockDiagonal_conjTranspose]
    congr 1
    funext z
    split <;> simp_all
  rw [hstar, ← onControls_mul, hA, onControls_one]

/-- A block-diagonal operator has norm at most a common bound on its blocks. -/
private theorem norm_blockDiagonal_le {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    [DecidableEq n] [DecidableEq o] (A : o → Matrix m n ℂ)
    {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ z, ‖A z‖ ≤ r) : ‖blockDiagonal A‖ ≤ r := by
  classical
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro v
  change ‖(EuclideanSpace.equiv (m × o) ℂ).symm (blockDiagonal A *ᵥ v)‖ ≤ r * ‖v‖
  let v₀ (z : o) : EuclideanSpace ℂ n :=
    (EuclideanSpace.equiv n ℂ).symm (fun i => v (i, z))
  have hmul (i : m) (z : o) :
      (blockDiagonal A *ᵥ v) (i, z) = (A z *ᵥ v₀ z) i := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, blockDiagonal_apply]
    rw [Finset.sum_eq_single z]
    · simp [v₀]
    · intro z' _ hz'
      simp [Ne.symm hz']
    · simp
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _)), mul_pow]
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  change (∑ i, ‖(blockDiagonal A *ᵥ v) (i, z)‖ ^ 2) ≤
    r ^ 2 * (∑ i, ‖v (i, z)‖ ^ 2)
  simp_rw [hmul]
  have h := (Matrix.l2_opNorm_mulVec (A z) (v₀ z)).trans
    (mul_le_mul_of_nonneg_right (hA z) (norm_nonneg _))
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mpr h
  simpa [EuclideanSpace.norm_sq_eq, mul_pow, v₀] using hs

/-- Controlling two operators on the same bits does not increase their operator distance. -/
theorem norm_onControls_sub_le {w : ℕ} (a c : Fin w) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖onControls a c A - onControls a c B‖ ≤ ‖A - B‖ := by
  rw [onControls, onControls, ← blockDiagonal_sub]
  apply norm_blockDiagonal_le _ (norm_nonneg _)
  intro z
  change ‖(if z a && z c then A else 1) - (if z a && z c then B else 1)‖ ≤ ‖A - B‖
  split_ifs
  · exact le_rfl
  · simp

/-- The phase and its inverse occupy the two auxiliary diagonal entries. -/
noncomputable def phaseBlock (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal fun b => if b = 0 then Complex.exp (θ * Complex.I) else
    Complex.exp ((-θ : ℝ) * Complex.I)

/-- A phase and its inverse form a special unitary auxiliary block. -/
theorem phaseBlock_mem_specialUnitary (θ : ℝ) :
    phaseBlock θ ∈ unitaryGroup (Fin 2) ℂ ∧ (phaseBlock θ).det = 1 := by
  have h (t : ℝ) : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hm (t : ℝ) : Complex.exp (t * Complex.I) * Complex.exp ((-t : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, Complex.ofReal_neg, neg_mul, add_neg_cancel, Complex.exp_zero]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    rw [phaseBlock, Matrix.star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext b
    by_cases hb : b = 0
    · simp [hb, Complex.mul_conj', h]
    · have hn : ‖Complex.exp (-(↑θ * Complex.I))‖ = 1 := by simpa using h (-θ)
      simp [hb, Complex.mul_conj', hn]
  · rw [phaseBlock, Matrix.det_diagonal, Fin.prod_univ_two]
    simpa using hm θ

/-- A diagonal phase applied when both data bits are true. -/
noncomputable def controlledPhase {w : ℕ} (a c : Fin w) (θ : ℝ) :
    Matrix (Reg w) (Reg w) ℂ :=
  diagonal fun z => if z a && z c then Complex.exp (θ * Complex.I) else 1

/-- Restriction of the ideal controlled special unitary to the clean auxiliary sector gives
the controlled-phase gate with its original phase. -/
theorem onControls_phaseBlock_clean {w : ℕ} (a c : Fin w) (θ : ℝ) :
    onControls a c (phaseBlock θ) * insertAux 0 = insertAux 0 * controlledPhase a c θ := by
  classical
  let phase := fun b : Fin 2 =>
    if b = 0 then Complex.exp (θ * Complex.I) else Complex.exp (-θ * Complex.I)
  have hdiag : onControls a c (phaseBlock θ) =
      diagonal (fun p : Padded w => if p.2 a && p.2 c then phase p.1 else 1) := by
    calc
      _ = blockDiagonal (fun z : Reg w =>
          diagonal (fun b : Fin 2 => if z a && z c then phase b else 1)) := by
        rw [onControls]
        congr 1
        funext z
        by_cases hz : z a && z c
        · simp [hz, phase, phaseBlock]
        · simp [hz]
      _ = _ := blockDiagonal_diagonal _
  rw [hdiag]
  rw [controlledPhase]
  ext ⟨i, x⟩ y
  rw [diagonal_mul, mul_diagonal]
  by_cases hi : i = 0 <;> by_cases hxy : x = y <;>
    simp [insertAux, hi, hxy, phase]

/-- If a padded operator is within `ε` of the intended clean-input action, the operator
from clean input to the dirty auxiliary sector has norm at most `ε`. -/
theorem leakage_le_of_clean_error {w : ℕ} (A : Matrix (Padded w) (Padded w) ℂ)
    (U : Matrix (Reg w) (Reg w) ℂ) {ε : ℝ}
    (h : ‖A * insertAux 0 - insertAux 0 * U‖ ≤ ε) :
    ‖(insertAux 1)ᴴ * (A * insertAux 0)‖ ≤ ε := by
  have hz : (insertAux (w := w) 1)ᴴ * (insertAux 0 * U) =
      (0 : Matrix (Reg w) (Reg w) ℂ) := by
    rw [← Matrix.mul_assoc, insertAux_adjoint_mul, ite_eq_right (by decide), zero_mul]
  have hsub : (insertAux (w := w) 1)ᴴ * (A * insertAux 0) =
      (insertAux 1)ᴴ * (A * insertAux 0 - insertAux 0 * U) := by
    rw [Matrix.mul_sub, hz, sub_zero]
  rw [hsub]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (mul_le_mul_of_nonneg_right (norm_insertAux_le 1) (norm_nonneg _)).trans
    (by simpa using h)

/-- Approximation of the determinant-one auxiliary phase block gives the same
phase-sensitive tolerance on the clean-input subspace of the controlled operator. -/
theorem controlledPhase_clean_error_le {w : ℕ} (a c : Fin w) (θ : ℝ)
    (V : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖onControls a c V * insertAux 0 - insertAux 0 * controlledPhase a c θ‖ ≤
      ‖V - phaseBlock θ‖ := by
  rw [← onControls_phaseBlock_clean, ← Matrix.sub_mul]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_insertAux_le 0) (norm_nonneg _)).trans ?_
  simpa using norm_onControls_sub_le a c V (phaseBlock θ)

end Qatlib.Foundations.GateSynthesis.LocalQFTSynth
