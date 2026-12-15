/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import Qatlib.Concepts.Algebraic.HiddenStructure.SemidirectHSP.Measurement.PgmSupport
public import Qatlib.Concepts.Algebraic.HiddenStructure.SemidirectHSP.RecoveryBounds.ReversibleWriteback
public import Qatlib.Concepts.Algebraic.HiddenStructure.SemidirectHSP.CosetStates.TensorEnsemble

/-!
# Spectral construction of pretty-good measurements

Builds the inverse square root and support projector from explicit spectral data,
with zero eigenvalues mapped to zero.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Matrix
open Qatlib.Concepts.SemidirectHSP.DihedralEnsemble Qatlib.Concepts.SemidirectHSP.BicharacterPairing
  Qatlib.Concepts.SemidirectHSP.DihedralCosets
open scoped ComplexOrder MatrixOrder

namespace Qatlib.Concepts.SemidirectHSP.PgmSpectrum

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {S : Matrix n n ℂ}

section State

variable {ι : Type*} [Fintype ι]

/-- The sum of all ensemble matrices before normalization. -/
def totalState (ρ : ι → Matrix n n ℂ) : Matrix n n ℂ := ∑ d, ρ d

/-- Avg state. -/
def avgState (ρ : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  ((Fintype.card ι : ℝ))⁻¹ • ∑ d, ρ d

omit [Fintype n] [DecidableEq n] in
/-- Write the ensemble average as a real scalar multiple of the total state. -/
theorem avgState_eq_smul (ρ : ι → Matrix n n ℂ) :
    avgState ρ = ((Fintype.card ι : ℝ))⁻¹ • totalState ρ := rfl

omit [Fintype n] [DecidableEq n] [Fintype ι] in
/-- A finite sum of Hermitian matrices is Hermitian. -/
theorem isHermitian_sum {s : Finset ι} {f : ι → Matrix n n ℂ}
    (h : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi

omit [Fintype n] [DecidableEq n] [Fintype ι] in
/-- A finite sum of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_sum {s : Finset ι} {f : ι → Matrix n n ℂ}
    (h : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Fintype n] [DecidableEq n] in
/-- The total of a Hermitian ensemble is Hermitian. -/
theorem totalState_isHermitian {ρ : ι → Matrix n n ℂ}
    (hρ : ∀ d, (ρ d).IsHermitian) : (totalState ρ).IsHermitian :=
  isHermitian_sum (fun d _ => hρ d)

omit [Fintype n] [DecidableEq n] in
/-- The total of a positive semidefinite ensemble is positive semidefinite. -/
theorem totalState_posSemidef {ρ : ι → Matrix n n ℂ}
    (hρ : ∀ d, (ρ d).PosSemidef) : (totalState ρ).PosSemidef :=
  posSemidef_sum (fun d _ => hρ d)

omit [Fintype n] [DecidableEq n] in
/-- The real normalization scalar preserves Hermitian symmetry. -/
theorem avgState_isHermitian {ρ : ι → Matrix n n ℂ}
    (hρ : ∀ d, (ρ d).IsHermitian) : (avgState ρ).IsHermitian := by
  have hT : (∑ d, ρ d).IsHermitian := isHermitian_sum (fun d _ => hρ d)
  rw [Matrix.IsHermitian, avgState, Matrix.conjTranspose_smul, hT]
  simp

omit [Fintype n] [DecidableEq n] in
/-- A normalized positive semidefinite ensemble average is positive semidefinite. -/
theorem avgState_posSemidef {ρ : ι → Matrix n n ℂ}
    (hρ : ∀ d, (ρ d).PosSemidef) : (avgState ρ).PosSemidef := by
  have hc : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
  have h := (totalState_posSemidef (n := n) hρ).smul (α := ℝ) hc
  simpa [avgState, totalState] using h

end State

section Spectral

/-- Spectral data for a Hermitian matrix with nonnegative eigenvalues. -/
structure SpecData (S : Matrix n n ℂ) where

  U : Matrix n n ℂ

  d : n → ℝ

  unitary : Uᴴ * U = 1

  nonneg : ∀ i, 0 ≤ d i

  spec : S = U * diagonal (fun i => (d i : ℂ)) * Uᴴ

/-- Take the reciprocal square root at a diagonal entry. -/
def rootDiag (d : n → ℝ) (i : n) : ℂ := (((Real.sqrt (d i))⁻¹ : ℝ) : ℂ)

/-- The diagonal support mask is zero exactly at zero eigenvalues. -/
def lamDiag (d : n → ℝ) (i : n) : ℂ := if d i = 0 then 0 else 1

/-- Transport the reciprocal square-root diagonal to the original basis. -/
def root (D : SpecData S) : Matrix n n ℂ :=
  D.U * diagonal (rootDiag D.d) * D.Uᴴ

/-- Transport the diagonal support mask to the original basis. -/
def supportProj (D : SpecData S) : Matrix n n ℂ :=
  D.U * diagonal (lamDiag D.d) * D.Uᴴ

omit [Fintype n] in
/-- Pointwise equal functions determine equal diagonal matrices. -/
theorem diagonal_congr {f g : n → ℂ} (h : ∀ i, f i = g i) :
    diagonal f = diagonal g := by
  ext i j
  simp [Matrix.diagonal_apply, h]

/-- Unitary conjugation commutes with the product of two matrices. -/
theorem sandwich_mul {U A B : Matrix n n ℂ} (hU : Uᴴ * U = 1) :
    (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
  calc (U * A * Uᴴ) * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ := by noncomm_ring
    _ = U * (A * B) * Uᴴ := by rw [hU]; noncomm_ring

/-- Unitary conjugation commutes with the product of three matrices. -/
theorem sandwich_mul3 {U A B C : Matrix n n ℂ} (hU : Uᴴ * U = 1) :
    (U * A * Uᴴ) * (U * B * Uᴴ) * (U * C * Uᴴ) = U * (A * B * C) * Uᴴ := by
  rw [sandwich_mul hU, sandwich_mul hU]

omit [Fintype n] in
/-- A diagonal matrix with real entries is self-adjoint. -/
theorem diagonal_selfAdjoint (d : n → ℝ) :
    (diagonal (fun i => (d i : ℂ)))ᴴ = diagonal (fun i => (d i : ℂ)) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp

omit [Fintype n] in
/-- The reciprocal-root diagonal is self-adjoint. -/
theorem diagonal_rootDiag_selfAdjoint (d : n → ℝ) :
    (diagonal (rootDiag d))ᴴ = diagonal (rootDiag d) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp [rootDiag]

/-- The inverse square root transported from spectral data is Hermitian. -/
theorem root_isHermitian (D : SpecData S) : (root D).IsHermitian := by
  rw [Matrix.IsHermitian, root, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, diagonal_rootDiag_selfAdjoint, Matrix.mul_assoc]

/-- Root diag key. -/
theorem rootDiag_key {d : ℝ} (hd : 0 ≤ d) :
    (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (d : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ)
      = if d = 0 then 0 else 1 := by
  by_cases h : d = 0
  · simp [h]
  · have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
    have hs : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hreal : (Real.sqrt d)⁻¹ * d * (Real.sqrt d)⁻¹ = 1 := by
      field_simp
      nlinarith [Real.sq_sqrt hd]
    have hcast : (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (d : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ)
        = ((1 : ℝ) : ℂ) := by
      have := congrArg ((↑) : ℝ → ℂ) hreal
      push_cast at this ⊢
      exact this
    simpa [h] using hcast

/-- For a positive eigenvalue, the product of two reciprocal roots gives the reciprocal eigenvalue. -/
theorem rootDiag_sq {d : ℝ} (hpos : 0 < d) :
    (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ) = ((d : ℂ))⁻¹ := by
  have hreal : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = d⁻¹ := by
    rw [← mul_inv]
    congr 1
    nlinarith [Real.sq_sqrt (le_of_lt hpos)]
  have := congrArg ((↑) : ℝ → ℂ) hreal
  push_cast at this
  simpa using this

/-- Conjugating the state by its generalized root gives the support projector. -/
theorem root_mul_state_mul_root (D : SpecData S) :
    root D * S * root D = supportProj D := by
  calc root D * S * root D
      = (D.U * diagonal (rootDiag D.d) * D.Uᴴ)
          * (D.U * diagonal (fun i => (D.d i : ℂ)) * D.Uᴴ)
          * (D.U * diagonal (rootDiag D.d) * D.Uᴴ) := by simp only [root, D.spec]
    _ = D.U * (diagonal (rootDiag D.d) * diagonal (fun i => (D.d i : ℂ))
          * diagonal (rootDiag D.d)) * D.Uᴴ := sandwich_mul3 D.unitary
    _ = supportProj D := by
        rw [supportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        rw [show diagonal (fun i => rootDiag D.d i * ↑(D.d i) * rootDiag D.d i)
              = diagonal (lamDiag D.d) from
            diagonal_congr fun i => by
              simp only [lamDiag]
              exact rootDiag_key (D.nonneg i)]

/-- Take the reciprocal of each nonzero eigenvalue and assign zero on the kernel. -/
def invDiag (d : n → ℝ) (i : n) : ℂ := if d i = 0 then 0 else ((d i : ℂ))⁻¹

omit [Fintype n] [DecidableEq n] in
/-- The square of the reciprocal-root diagonal agrees with the generalized inverse diagonal. -/
theorem rootDiag_mul_self {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (i : n) :
    rootDiag d i * rootDiag d i = invDiag d i := by
  by_cases h : d i = 0
  · simp [rootDiag, invDiag, h]
  · simp only [rootDiag, invDiag, h, ite_false]
    exact rootDiag_sq (lt_of_le_of_ne (hd i) (Ne.symm h))

/-- Inverse diag key left. -/
theorem invDiag_key_left {d : ℝ} (hd : 0 ≤ d) :
    (d : ℂ) * (if d = 0 then 0 else ((d : ℂ))⁻¹) * (d : ℂ) = (d : ℂ) := by
  by_cases h : d = 0
  · simp [h]
  · have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
    have hne : (d : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
    simp only [h, ite_false]
    field_simp

/-- Inverse diag key right. -/
theorem invDiag_key_right {d : ℝ} (hd : 0 ≤ d) :
    (if d = 0 then 0 else ((d : ℂ))⁻¹) * (d : ℂ) * (if d = 0 then 0 else ((d : ℂ))⁻¹)
      = (if d = 0 then 0 else ((d : ℂ))⁻¹) := by
  by_cases h : d = 0
  · simp [h]
  · have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
    have hne : (d : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
    simp only [h, ite_false]
    field_simp

/-- The squared inverse root is the generalized inverse obtained from its spectral data. -/
theorem root_mul_root (D : SpecData S) :
    root D * root D = D.U * diagonal (invDiag D.d) * D.Uᴴ := by
  rw [root, sandwich_mul D.unitary, Matrix.diagonal_mul_diagonal]
  rw [show diagonal (fun i => rootDiag D.d i * rootDiag D.d i) = diagonal (invDiag D.d) from
    diagonal_congr fun i => rootDiag_mul_self D.nonneg i]

/-- Package the spectral construction as the generalized inverse root required by the support interface. -/
def toPGMRoot (D : SpecData S) : Qatlib.Concepts.SemidirectHSP.PgmSupport.PGMRoot S where
  root := root D
  herm := root_isHermitian D
  ginv_left := by
    calc S * (root D * root D) * S
        = (D.U * diagonal (fun i => (D.d i : ℂ)) * D.Uᴴ)
            * (D.U * diagonal (invDiag D.d) * D.Uᴴ)
            * (D.U * diagonal (fun i => (D.d i : ℂ)) * D.Uᴴ) := by
          simp only [root_mul_root, D.spec]
      _ = D.U * (diagonal (fun i => (D.d i : ℂ)) * diagonal (invDiag D.d)
            * diagonal (fun i => (D.d i : ℂ))) * D.Uᴴ := sandwich_mul3 D.unitary
      _ = D.U * diagonal (fun i => (D.d i : ℂ)) * D.Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          rw [show diagonal (fun i => ↑(D.d i) * invDiag D.d i * ↑(D.d i))
                = diagonal (fun i => (D.d i : ℂ)) from
              diagonal_congr fun i => invDiag_key_left (D.nonneg i)]
      _ = S := D.spec.symm
  ginv_right := by
    calc (root D * root D) * S * (root D * root D)
        = (D.U * diagonal (invDiag D.d) * D.Uᴴ)
            * (D.U * diagonal (fun i => (D.d i : ℂ)) * D.Uᴴ)
            * (D.U * diagonal (invDiag D.d) * D.Uᴴ) := by
          simp only [root_mul_root, D.spec]
      _ = D.U * (diagonal (invDiag D.d) * diagonal (fun i => (D.d i : ℂ))
            * diagonal (invDiag D.d)) * D.Uᴴ := sandwich_mul3 D.unitary
      _ = D.U * diagonal (invDiag D.d) * D.Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          rw [show diagonal (fun i => invDiag D.d i * ↑(D.d i) * invDiag D.d i)
                = diagonal (invDiag D.d) from
              diagonal_congr fun i => invDiag_key_right (D.nonneg i)]
      _ = root D * root D := (root_mul_root D).symm

/-- Conjugate an ensemble term by the inverse square root of its sum. -/
def pgmEffect (D : SpecData S) (ρd : Matrix n n ℂ) : Matrix n n ℂ :=
  root D * ρd * root D

/-- Conjugating a positive semidefinite ensemble matrix by the Hermitian root preserves positivity. -/
theorem pgmEffect_posSemidef (D : SpecData S) {ρd : Matrix n n ℂ}
    (h : ρd.PosSemidef) : (pgmEffect D ρd).PosSemidef := by
  have hr : (root D)ᴴ = root D := root_isHermitian D
  have h' := h.mul_mul_conjTranspose_same (root D)
  simpa [pgmEffect, hr] using h'

/-- An effect of a positive semidefinite ensemble matrix is Hermitian. -/
theorem pgmEffect_isHermitian (D : SpecData S) {ρd : Matrix n n ℂ}
    (h : ρd.IsHermitian) : (pgmEffect D ρd).IsHermitian := by
  rw [Matrix.IsHermitian, pgmEffect, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    root_isHermitian D, h, Matrix.mul_assoc]

/-- When the state is the sum of the ensemble, the effects add to the support projector. -/
theorem sum_pgmEffect_eq_supportProj (D : SpecData S) {ι : Type*} [Fintype ι]
    (ρ : ι → Matrix n n ℂ) (hS : ∑ d, ρ d = S) :
    ∑ d, pgmEffect D (ρ d) = supportProj D := by
  have hmove : (∑ d, pgmEffect D (ρ d)) = root D * (∑ d, ρ d) * root D := by
    simp only [pgmEffect, Finset.mul_sum, Finset.sum_mul]
  rw [hmove, hS, root_mul_state_mul_root]

end Spectral

section Statements

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Qatlib.Concepts.SemidirectHSP.PgmSupport in
/-- The uniform average of the state–effect trace pairings. -/
def avgSucc (E ρ : ι → Matrix n n ℂ) : ℝ := Qatlib.Concepts.SemidirectHSP.PgmSupport.succProbOf E ρ

/-- Every admissible competing measurement has success bounded by the PGM success. -/
def PGMIsOptimal (D : SpecData S) (σ : ι → Matrix n n ℂ) : Prop :=
  ∀ N : ι → Matrix n n ℂ, (∀ d, (N d).PosSemidef) →
    (0 ≤ 1 - ∑ d, N d) →
    avgSucc N σ ≤ avgSucc (pgmEffect D ∘ σ) σ

/-- The PGM achieves the specified formula and dominates competing measurements. -/
def PGMFormulaOptimal (D : SpecData S) (σ : ι → Matrix n n ℂ) (P₀ : ℝ) : Prop :=
  avgSucc (pgmEffect D ∘ σ) σ = P₀ ∧ PGMIsOptimal D σ

/-- The specified cardinality bound holds uniformly over admissible measurements. -/
def AnyMeasurementBound (σ : ι → Matrix n n ℂ) (K Q : ℝ) : Prop :=
  ∀ N : ι → Matrix n n ℂ, (∀ d, (N d).PosSemidef) → (0 ≤ 1 - ∑ d, N d) →
    avgSucc N σ ≤ K / Q

omit [DecidableEq ι] in
/-- Pretty-good measurement optimal equivalence forall upper bound formula. -/
theorem pgmOptimal_iff_forall_le_formula (D : SpecData S) (σ : ι → Matrix n n ℂ) {P₀ : ℝ}
    (hP : avgSucc (pgmEffect D ∘ σ) σ = P₀) :
    PGMIsOptimal D σ ↔
      ∀ N : ι → Matrix n n ℂ, (∀ d, (N d).PosSemidef) → (0 ≤ 1 - ∑ d, N d) →
        avgSucc N σ ≤ P₀ := by
  constructor
  · intro h N hN hcompl
    rw [← hP]
    exact h N hN hcompl
  · intro h N hN hcompl
    rw [hP]
    exact h N hN hcompl

omit [DecidableEq ι] in
/-- Optimal upper bound of any bound. -/
theorem optimal_le_of_any_bound (D : SpecData S) (σ : ι → Matrix n n ℂ) {K Q : ℝ}
    (h : AnyMeasurementBound σ K Q)
    (hE : ∀ d : ι, (pgmEffect D (σ d)).PosSemidef)
    (hcompl : (0 : Matrix n n ℂ) ≤ (1 : Matrix n n ℂ) - ∑ d : ι, pgmEffect D (σ d)) :
    avgSucc (pgmEffect D ∘ σ) σ ≤ K / Q :=
  h (pgmEffect D ∘ σ) hE hcompl

/-- The Yuen–Kennedy–Lax positivity condition for the proposed measurement. -/
def YKLCondition (p : ι → ℝ) (ρ M : ι → Matrix n n ℂ) : Prop :=
  ∀ j, (∑ i, ((p i : ℝ) : ℂ) • (M i * ρ i * M i) - ((p j : ℝ) : ℂ) • ρ j).PosSemidef

/-- A sufficient optimality rule using the Yuen–Kennedy–Lax condition. -/
def YKLSufficiency (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (p : ι → ℝ) (ρ M : ι → Matrix n n ℂ),
    (∀ d, (M d).PosSemidef) → (0 ≤ 1 - ∑ d, M d) →
    YKLCondition p ρ M → ∀ N : ι → Matrix n n ℂ, (∀ d, (N d).PosSemidef) →
      (0 ≤ 1 - ∑ d, N d) → avgSucc N ρ ≤ avgSucc M ρ

/-- Optimality criterion. -/
structure OptimalityCriterion (D : SpecData S) (σ : ι → Matrix n n ℂ) : Prop where

  ykl : YKLCondition (fun _ => 1) σ (pgmEffect D ∘ σ)

  optimal : PGMIsOptimal D σ

/-- Apply the given sufficiency rule to construct an optimality certificate for the PGM. -/
theorem optimalityCriterion_of_ykl (D : SpecData S) (σ : ι → Matrix n n ℂ)
    (hE : ∀ d : ι, (pgmEffect D (σ d)).PosSemidef)
    (hcompl : (0 : Matrix n n ℂ) ≤ (1 : Matrix n n ℂ) - ∑ d : ι, pgmEffect D (σ d))
    (hYKL : YKLSufficiency (n := n) ι)
    (hykl : YKLCondition (fun _ => 1) σ (pgmEffect D ∘ σ)) :
    OptimalityCriterion (n := n) (S := S) (ι := ι) D σ where
  ykl := hykl
  optimal := hYKL (fun _ => 1) σ (pgmEffect D ∘ σ) hE hcompl hykl

end Statements

section TensorStatements

/-- The tensor success formula is achievable and maximal among all measurements. -/
def OptimalTensorSuccess {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Qatlib.Concepts.SemidirectHSP.BicharacterPairing.Bichar q1) (c2 : Qatlib.Concepts.SemidirectHSP.BicharacterPairing.Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (k : ℕ) : Prop :=
  ∃ M : POVM (ZMod q1 × ZMod q2) (Qatlib.Concepts.SemidirectHSP.TensorEnsemble.TensorBasisIndex q1 q2 m k),
    succProb (ZMod q1 × ZMod q2) (Qatlib.Concepts.SemidirectHSP.TensorEnsemble.TensorBasisIndex q1 q2 m k) M
        (fun d => Qatlib.Concepts.SemidirectHSP.TensorEnsemble.rhoStateK c1 c2 M1 M2 k d) = Qatlib.Concepts.SemidirectHSP.TensorEnsemble.psuccFormulaK M1 M2 k ∧
      ∀ M' : POVM (ZMod q1 × ZMod q2) (Qatlib.Concepts.SemidirectHSP.TensorEnsemble.TensorBasisIndex q1 q2 m k),
        succProb (ZMod q1 × ZMod q2) (Qatlib.Concepts.SemidirectHSP.TensorEnsemble.TensorBasisIndex q1 q2 m k) M'
            (fun d => Qatlib.Concepts.SemidirectHSP.TensorEnsemble.rhoStateK c1 c2 M1 M2 k d)
          ≤ succProb (ZMod q1 × ZMod q2) (Qatlib.Concepts.SemidirectHSP.TensorEnsemble.TensorBasisIndex q1 q2 m k) M
              (fun d => Qatlib.Concepts.SemidirectHSP.TensorEnsemble.rhoStateK c1 c2 M1 M2 k d)

/-- An unconditional optimum gives an optimum on the specified domain. -/
theorem optimal_tensor_success_on_domain {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Qatlib.Concepts.SemidirectHSP.BicharacterPairing.Bichar q1) (c2 : Qatlib.Concepts.SemidirectHSP.BicharacterPairing.Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hdom : Qatlib.Concepts.SemidirectHSP.TensorEnsemble.OptimalityDomain q1 q2 m k) :
    OptimalTensorSuccess c1 c2 M1 M2 k →
      Qatlib.Concepts.SemidirectHSP.TensorEnsemble.OptimalTensorSuccessOnDomain c1 c2 M1 M2 k hdom := by
  rintro ⟨M, h1, h2⟩
  exact ⟨M, h1, h2⟩

/-- The cardinality upper bound asserted for every measurement of the tensor ensemble. -/
def TensorSuccessCardinalityBound {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Qatlib.Concepts.SemidirectHSP.BicharacterPairing.Bichar q1) (c2 : Qatlib.Concepts.SemidirectHSP.BicharacterPairing.Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (k : ℕ) : Prop :=
  ∀ M : POVM (ZMod q1 × ZMod q2) (Qatlib.Concepts.SemidirectHSP.TensorEnsemble.TensorBasisIndex q1 q2 m k),
    succProb (ZMod q1 × ZMod q2) (Qatlib.Concepts.SemidirectHSP.TensorEnsemble.TensorBasisIndex q1 q2 m k) M
        (fun d => Qatlib.Concepts.SemidirectHSP.TensorEnsemble.rhoStateK c1 c2 M1 M2 k d)
      ≤ min (((m : ℝ) ^ k)) (((q1 * q2 : ℕ) : ℝ)) / (((q1 * q2 : ℕ) : ℝ))

/-- Apply the asserted cardinality upper bound to a specified measurement. -/
theorem tensor_success_le_of_cardinality_bound {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Qatlib.Concepts.SemidirectHSP.BicharacterPairing.Bichar q1) (c2 : Qatlib.Concepts.SemidirectHSP.BicharacterPairing.Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hF : TensorSuccessCardinalityBound c1 c2 M1 M2 k)
    (M : POVM (ZMod q1 × ZMod q2) (Qatlib.Concepts.SemidirectHSP.TensorEnsemble.TensorBasisIndex q1 q2 m k)) :
    succProb (ZMod q1 × ZMod q2) (Qatlib.Concepts.SemidirectHSP.TensorEnsemble.TensorBasisIndex q1 q2 m k) M
        (fun d => Qatlib.Concepts.SemidirectHSP.TensorEnsemble.rhoStateK c1 c2 M1 M2 k d)
      ≤ min (((m : ℝ) ^ k)) (((q1 * q2 : ℕ) : ℝ)) / (((q1 * q2 : ℕ) : ℝ)) :=
  hF M

end TensorStatements

section ReversibleCircuits

variable {w : ℕ}

/-- Reg. -/
abbrev Reg (w : ℕ) := Fin (2 ^ w)

/-- Gate. -/
abbrev Gate (w : ℕ) := Reg w → Reg w

/-- Circuit. -/
abbrev Circuit (w : ℕ) := List (Gate w)

/-- Eval. -/
def eval (c : Circuit w) : Reg w → Reg w := c.foldr (fun g f => g ∘ f) id

/-- Gate count. -/
def gateCount (c : Circuit w) : ℕ := c.length

/-- Gate count identity length. -/
theorem gateCount_eq_length (c : Circuit w) : gateCount c = c.length := rfl

/-- Eval nil. -/
theorem eval_nil : eval ([] : Circuit w) = id := rfl

/-- Eval cons apply. -/
theorem eval_cons_apply (g : Gate w) (c : Circuit w) (x : Reg w) :
    eval (g :: c) x = g (eval c x) := rfl

/-- Eval singleton. -/
theorem eval_singleton (g : Gate w) : eval [g] = g := rfl

/-- Eval append. -/
theorem eval_append (a b : Circuit w) : eval (a ++ b) = eval a ∘ eval b := by
  induction a with
  | nil => simp [eval]
  | cons g t ih =>
      simp only [List.cons_append, eval, List.foldr_cons] at ih ⊢
      rw [ih, Function.comp_assoc]

/-- Eval injective. -/
theorem eval_injective (c : Circuit w) (h : ∀ g ∈ c, Function.Injective g) :
    Function.Injective (eval c) := by
  induction c with
  | nil =>
      intro x y hxy
      change x = y at hxy
      exact hxy
  | cons g t ih =>
      intro x y hxy
      simp only [eval_cons_apply] at hxy
      have hg : Function.Injective g := h g (by simp)
      have ht : ∀ g' ∈ t, Function.Injective g' := fun g' hg' => h g' (by simp [hg'])
      exact ih ht (hg hxy)

/-- Eval bijective. -/
theorem eval_bijective (c : Circuit w) (h : ∀ g ∈ c, Function.Bijective g) :
    Function.Bijective (eval c) := by
  have hinj : Function.Injective (eval c) := eval_injective c (fun g hg => (h g hg).1)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- Exists inverse circuit. -/
theorem exists_inverse_circuit (c : Circuit w) (h : ∀ g ∈ c, Function.Bijective g) :
    ∃ c' : Circuit w, c'.length = c.length ∧ eval c' ∘ eval c = id := by
  induction c with
  | nil => exact ⟨[], rfl, by simp [eval]⟩
  | cons g t ih =>
      have ht : ∀ g' ∈ t, Function.Bijective g' := fun g' hg' => h g' (by simp [hg'])
      obtain ⟨t', hlen, htinv⟩ := ih ht
      refine ⟨t' ++ [Function.invFun g], by simp [hlen], ?_⟩
      have hg : Function.Bijective g := h g (by simp)
      have hgg : ∀ y, Function.invFun g (g y) = y :=
        fun y => Function.leftInverse_invFun hg.injective y
      have h2 : eval (t' ++ [Function.invFun g]) = eval t' ∘ Function.invFun g := by
        rw [eval_append, eval_singleton]
      rw [h2]
      funext x
      simp only [Function.comp_apply]
      rw [eval_cons_apply, hgg]
      exact congrFun htinv x

/-- Circuit action bijective and reversible. -/
theorem circuit_action_bijective_and_reversible (c : Circuit w) (h : ∀ g ∈ c, Function.Bijective g) :
    Function.Bijective (eval c) ∧
      (∃ c' : Circuit w, c'.length = c.length ∧ eval c' ∘ eval c = id) :=
  ⟨eval_bijective c h, exists_inverse_circuit c h⟩

end ReversibleCircuits

section CauchySchwarz

/-- Gram bound. -/
theorem gram_bound {p : ℕ} (c : Fin p → ℂ) (s : Fin p → ℝ) (g : Fin p → Fin p → ℂ)
    (hc : ∀ u, ‖c u‖ ≤ 1)
    (hg : ∀ u v, ‖g u v‖ ≤ Real.sqrt (s u) * Real.sqrt (s v)) :
    ‖∑ u, ∑ v, c u * (starRingEnd ℂ) (c v) * g u v‖
      ≤ (∑ u, Real.sqrt (s u)) ^ 2 := by
  have h1 : ‖∑ u, ∑ v, c u * (starRingEnd ℂ) (c v) * g u v‖
      ≤ ∑ u, ∑ v, Real.sqrt (s u) * Real.sqrt (s v) := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun u _ => ?_)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun v _ => ?_)
    calc ‖c u * (starRingEnd ℂ) (c v) * g u v‖
        = ‖c u‖ * ‖c v‖ * ‖g u v‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj]
      _ ≤ 1 * 1 * (Real.sqrt (s u) * Real.sqrt (s v)) := by
          have hu : ‖c u‖ ≤ 1 := hc u
          have hv : ‖c v‖ ≤ 1 := hc v
          have h1 : ‖c u‖ * ‖c v‖ ≤ 1 * 1 :=
            mul_le_mul hu hv (norm_nonneg _) (by norm_num)
          exact mul_le_mul h1 (hg u v) (norm_nonneg _) (by positivity)
      _ = Real.sqrt (s u) * Real.sqrt (s v) := by ring
  calc ‖∑ u, ∑ v, c u * (starRingEnd ℂ) (c v) * g u v‖
      ≤ ∑ u, ∑ v, Real.sqrt (s u) * Real.sqrt (s v) := h1
    _ = (∑ u, Real.sqrt (s u)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]

/-- Peak upper bound full. -/
theorem peak_le_full {p Q : ℕ} (hp : 0 < p) (hQ : 0 < Q) (s : Fin p → ℝ)
    (h0 : ∀ u, 0 ≤ s u) (h1 : ∀ u, s u ≤ 1) (c : Fin p → ℂ) (g : Fin p → Fin p → ℂ)
    (hc : ∀ u, ‖c u‖ ≤ 1)
    (hg : ∀ u v, ‖g u v‖ ≤ Real.sqrt (s u) * Real.sqrt (s v)) :
    ‖∑ u, ∑ v, c u * (starRingEnd ℂ) (c v) * g u v‖ / ((p : ℝ) * (Q : ℝ))
      ≤ (p : ℝ) / (Q : ℝ) := by
  have hpq : (0:ℝ) < (p : ℝ) * (Q : ℝ) := by
    have h1' : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp
    have h2' : (0:ℝ) < (Q:ℝ) := by exact_mod_cast hQ
    exact mul_pos h1' h2'
  have hstep : ‖∑ u, ∑ v, c u * (starRingEnd ℂ) (c v) * g u v‖ / ((p : ℝ) * (Q : ℝ))
      ≤ (∑ u, Real.sqrt (s u)) ^ 2 / ((p : ℝ) * (Q : ℝ)) :=
    div_le_div_of_nonneg_right (gram_bound c s g hc hg) (le_of_lt hpq)
  exact le_trans hstep (Qatlib.Concepts.SemidirectHSP.ReversibleWriteback.peak_le hp hQ s h0 h1)

end CauchySchwarz

end

end Qatlib.Concepts.SemidirectHSP.PgmSpectrum
