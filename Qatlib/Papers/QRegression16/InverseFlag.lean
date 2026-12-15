/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.QRegression16.MainResults.Readout.SourceReadout
public import Qatlib.Foundations.Information.States.TensorRegisters.HadamardReadout.DirectSum
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CyclicRecovery.AlgebraicOracle

/-!
# Reciprocal rotation and sign-preserving prediction

[QRegression16], Section III.C–D, Eqs. (8)–(10). The QPE label controls
a flag rotation and is then uncomputed. In the accepted branch the input
singular coefficient multiplies the reciprocal eigenvalue, leaving the
inverse singular coefficient. The last Hadamard reads the real overlap of
the two prepared states.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.QRegression16.InverseFlag

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.TensorRegisters.HadamardReadout
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Papers.QRegression16.MainResults.SourceModel
open Qatlib.Papers.QRegression16.MainResults.Readout
open scoped ComplexInnerProductSpace

/-- The real two-dimensional flag rotation at one decoded label. -/
def reciprocalGate (r : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of (fun out inBit => if out = inBit then (Real.sqrt (1 - r ^ 2) : ℂ)
    else if out then (r : ℂ) else -(r : ℂ))

/-- If the reciprocal coefficient is feasible, the exact flag gate is unitary. -/
theorem reciprocal_unitary (r : ℝ) (h : r ^ 2 ≤ 1) :
    reciprocalGate r ∈ Matrix.unitaryGroup Bool ℂ := by
  have hs : ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (r : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr h)
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  rw [pow_two] at hs
  cases i <;> cases j <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, reciprocalGate]
  · rw [hs]; ring
  · ring
  · ring
  · rw [hs]; ring

/-- The exact spectral label is written into a clean scratch register. -/
def inverseInput {G : Type*} [Zero G] [DecidableEq G] {r : ℕ}
    (σ : Fin r → ℝ) : QState ((Bool × Fin r) × G) :=
  fun ((b, j), e) => if b = false ∧ e = 0 then (σ j : ℂ) else 0

/-- Apply the reciprocal gate on the flag slice, leaving the spectral address unchanged. -/
def rotateFlag {G : Type*} {r : ℕ} (decode : G → ℝ)
    (ψ : QState ((Bool × Fin r) × G)) : QState ((Bool × Fin r) × G) :=
  fun ((b, j), e) => ApplyGate (reciprocalGate (decode e)) (fun a => ψ ((a, j), e)) b

/-- The chronological circuit writes the spectral label, rotates the flag, then reverses
the label write. This is the ideal-eigenlabel interface of Step C. -/
def inverseWord {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] {r : ℕ}
    (σ : Fin r → ℝ) (label : Fin r → G) (decode : G → ℝ) :
    QState ((Bool × Fin r) × G) :=
  let q : Bool × Fin r → G := fun p => label p.2
  ApplyGate (AddOracle (-q)) (rotateFlag decode
    (ApplyGate (AddOracle q) (inverseInput σ)))

/-- The write and reverse-write leave nonzero accepted amplitude only at a clean scratch
label, with the exact product of the original singular value and the reciprocal coefficient. -/
theorem accepted_inverse_clean {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {r : ℕ} (σ : Fin r → ℝ) (label : Fin r → G) (decode : G → ℝ) (j : Fin r) (e : G) :
    inverseWord σ label decode ((true, j), e) =
      if e = 0 then (σ j : ℂ) * (decode (label j) : ℂ) else 0 := by
  unfold inverseWord
  rw [applyGate_addOracle]
  dsimp [rotateFlag]
  have hrot (a : ℝ) (ψ : QState Bool) :
      ApplyGate (reciprocalGate a) ψ true =
        ((Real.sqrt (1 - a ^ 2) : ℝ) : ℂ) * ψ true + (a : ℂ) * ψ false := by
    simp [ApplyGate, Matrix.mulVec, dotProduct, reciprocalGate, add_comm]
  rw [hrot]
  by_cases h : e = 0
  · subst e
    simp [applyGate_addOracle, inverseInput, mul_comm]
  · simp [applyGate_addOracle, inverseInput, h]

/-- With the reciprocal label of Eq. (8), the accepted coefficient is c/σ as in Eq. (9).
In particular this expression uses the original σ amplitude before the rotation. -/
theorem accepted_inverse_singular {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {r : ℕ} (σ : Fin r → ℝ) (label : Fin r → G) (decode : G → ℝ) (c : ℝ)
    (hσ : ∀ j, σ j ≠ 0) (hlabel : ∀ j, decode (label j) = c / (σ j) ^ 2)
    (j : Fin r) :
    inverseWord σ label decode ((true, j), 0) = (((c / σ j : ℝ)) : ℂ) := by
  rw [accepted_inverse_clean, ite_eq_left rfl, hlabel]
  push_cast
  have h : (σ j : ℂ) ≠ 0 := by exact_mod_cast hσ j
  field_simp

/-- Real amplitude data, viewed in the finite complex Hilbert-space representation. -/
def embed {I : Type*} (u : I → ℝ) : EuclideanSpace ℂ I := WithLp.toLp 2 fun j => (u j : ℂ)

/-- The real part of the complex overlap of two real inputs is their real dot product. -/
theorem embed_inner {I : Type*} [Fintype I] (u v : I → ℝ) :
    (⟪embed u, embed v⟫).re = sourceInner u v := by
  have h : ⟪embed u, embed v⟫ = (sourceInner u v : ℂ) := by
    rw [PiLp.inner_apply, sourceInner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply', Complex.ofReal_mul]
    change (starRingEnd ℂ) (u i : ℂ) * (v i : ℂ) = _
    rw [Complex.conj_ofReal]
  simpa only [Complex.ofReal_re] using congrArg Complex.re h

/-- Eq. (10) with a physical Hadamard on the control qubit. The signed binary expectation
equals the SVD prediction times its stated normalization factor. -/
theorem signed_prediction {M N R : ℕ} (σ : Fin R → ℝ)
    (U : Matrix (Fin M) (Fin R) ℝ) (V : Matrix (Fin N) (Fin R) ℝ)
    (c p : ℝ) (x : Fin N → ℝ) (y : Fin M → ℝ)
    (h₁ : ‖embed (psiOne σ U V c p)‖ = 1) (h₂ : ‖embed (psiTwo x y)‖ = 1) :
    let w := hadamard (equalBranches (embed (psiOne σ U V c p)) (embed (psiTwo x y)))
    branchWeight w false - branchWeight w true =
      (c / Real.sqrt p) * predictionFromSVD σ U V x y := by
  dsimp only
  rw [zero_probability _ _ h₁ h₂, one_probability _ _ h₁ h₂, embed_inner,
    inner_psiOne_psiTwo]
  unfold predictionFromSVD
  have hscale : (∑ r, (c / σ r) * ((Vᵀ *ᵥ x) r) * ((Uᵀ *ᵥ y) r)) =
      c * ∑ r, (σ r)⁻¹ * ((Vᵀ *ᵥ x) r) * ((Uᵀ *ᵥ y) r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp only [div_eq_mul_inv]
    ring
  rw [hscale]
  ring

end Qatlib.Papers.QRegression16.InverseFlag
