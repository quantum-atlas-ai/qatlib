/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.QGaussProc15.MainResults.FlaggedReadout
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CyclicRecovery.AlgebraicOracle

/-!
# Flagged inverse readout in Gaussian process regression

[QGaussProc15], the five steps on pages 3–4.
The preparation supplies the two data states in spectral coordinates. A
controlled phase-register write supplies the spectral label for a rotation on
the inverse flag. Its inverse clears the phase register. The last Hadamard
on the control and the two flag tests implement the signed observable.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.QGaussProc15.ControlledReadout

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Papers.QGaussProc15.MainResults.FlaggedReadout

/-- The source registers A, B, C and D before adjoining the spectral scratch register E. -/
abbrev Data (n : ℕ) := Bool × Fin n × Bool × Bool

/-- The two conditional state preparations, with D set to one only on the bypass branch. -/
def prepared {G : Type*} [Zero G] [DecidableEq G] {n : ℕ} (b : PreparedBranches n) :
    QState (Data n × G) :=
  fun ((a, j, c, d), e) =>
    if e = 0 ∧ d = !a then
      ((if a then if c then b.vAccept j else b.vReject j
        else if c then b.uAccept j else b.uReject j : ℝ) : ℂ) / Real.sqrt 2
    else 0

/-- The controlled phase-estimation interface writes the eigenvalue label only when A and C
are both one. -/
def labelWord {G : Type*} [Zero G] {n : ℕ} (label : Fin n → G) : Data n → G :=
  fun (a, j, c, _) => if a && c then label j else 0

/-- The exact two-dimensional real rotation used at a fixed spectral label. -/
def rotMatrix (r : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun d k =>
    if d = k then (Real.sqrt (1 - r ^ 2) : ℂ)
    else if d then (r : ℂ) else -(r : ℂ)

/-- A feasible inverse amplitude gives a unitary rotation on the inverse flag. -/
theorem rotation_unitary (r : ℝ) (h : r ^ 2 ≤ 1) :
    rotMatrix r ∈ Matrix.unitaryGroup Bool ℂ := by
  have hs : ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (r : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr h)
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  rw [pow_two] at hs
  cases i <;> cases j <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, rotMatrix]
  · rw [hs]
    ring
  · ring
  · ring
  · rw [hs]
    ring

/-- The inverse flag receives the two-dimensional gate at fixed control, index, and spectral
labels. Its action on each slice is an ordinary matrix-vector multiplication. -/
def rotate {G : Type*} {n : ℕ} (decode : G → ℝ) (ψ : QState (Data n × G)) :
    QState (Data n × G) :=
  fun ((a, j, c, d), e) => if a && c then
    ApplyGate (rotMatrix (decode e)) (fun t => ψ ((a, j, c, t), e)) d
  else ψ ((a, j, c, d), e)

/-- Run the additive phase label, rotate the flag, and reverse the label write. -/
def inverseStage {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] {n : ℕ}
    (b : PreparedBranches n) (label : Fin n → G) (decode : G → ℝ) :
    QState (Data n × G) :=
  ApplyGate (AddOracle (-labelWord label))
    (rotate decode (ApplyGate (AddOracle (labelWord label)) (prepared b)))

/-- Controlled rotation preserves the spectral label, so the final inverse clears E
on every basis address of the original support. -/
theorem spectral_register_clean {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {n : ℕ} (b : PreparedBranches n) (label : Fin n → G) (decode : G → ℝ)
    (x : Data n) (e : G) (h : e ≠ 0) : inverseStage b label decode (x, e) = 0 := by
  rcases x with ⟨a, j, c, d⟩
  unfold inverseStage
  rw [applyGate_addOracle]
  have hz (k : Bool) : ApplyGate (AddOracle (labelWord label)) (prepared b)
      ((a, j, c, k), e - (-labelWord label) (a, j, c, d)) = 0 := by
    rw [applyGate_addOracle]
    simp [labelWord, prepared, h]
  dsimp only [rotate]
  have hzero : (fun k => ApplyGate (AddOracle (labelWord label)) (prepared b)
      ((a, j, c, k), e - (-labelWord label) (a, j, c, d))) = (0 : QState Bool) :=
    funext hz
  rw [hzero, hz d]
  simp [ApplyGate]

/-- The clean double-accept sector obtained by running the reciprocal rotation. -/
theorem accepted_amplitude {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {n : ℕ} (b : PreparedBranches n) (label : Fin n → G) (decode : G → ℝ)
    (a : Bool) (j : Fin n) : inverseStage b label decode ((a, j, true, true), 0) =
      if a then ((b.vAccept j * decode (label j) : ℝ) : ℂ) / Real.sqrt 2
      else (b.uAccept j : ℂ) / Real.sqrt 2 := by
  unfold inverseStage
  rw [applyGate_addOracle]
  cases a
  · simp [labelWord, rotate, applyGate_addOracle, prepared]
  · have hrot (r : ℝ) (ψ : QState Bool) :
        ApplyGate (rotMatrix r) ψ true = (r : ℂ) * ψ false +
          (Real.sqrt (1 - r ^ 2) : ℂ) * ψ true := by
      simp [ApplyGate, Matrix.mulVec, dotProduct, rotMatrix, add_comm]
    simp [labelWord, rotate, hrot, applyGate_addOracle, prepared]
    ring

/-- Hadamard on register A in the doubly accepted sector, followed by a basis measurement. -/
def acceptedOutput {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] {n : ℕ}
    (b : PreparedBranches n) (label : Fin n → G) (decode : G → ℝ)
    (j : Fin n) : QState Bool :=
  ApplyGate Hadamard (fun a => inverseStage b label decode ((a, j, true, true), 0))

/-- The two measured sign weights of the executed register sequence match the published
flagged law. The rejected outcomes have measured observable value zero. -/
theorem accepted_sign_weights {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {n : ℕ} (b : PreparedBranches n) (label : Fin n → G) (decode : G → ℝ) (m : Bool) :
    (∑ j, BornProb (acceptedOutput b label decode j) m) =
      signWeight b (decode ∘ label) (!m) := by
  unfold signWeight
  apply Finset.sum_congr rfl
  intro j _
  have hr : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq := sqrt2_sq
  have hamp : acceptedOutput b label decode j m =
      (((b.uAccept j + (if !m then 1 else -1) * (b.vAccept j * decode (label j))) / 2 : ℝ) : ℂ) := by
    unfold acceptedOutput
    simp only [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_bool, accepted_amplitude]
    cases m <;> simp [Hadamard] <;> field_simp [hr] <;> rw [hsq] <;> ring
  rw [BornProb, hamp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

/-- The signed observable computed from the actual double-accept Hadamard outcomes is the
spectral overlap after the reciprocal rotation. -/
theorem signed_inverse_readout {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {n : ℕ} (b : PreparedBranches n) (label : Fin n → G) (decode : G → ℝ) :
    (∑ j, BornProb (acceptedOutput b label decode j) false) -
      (∑ j, BornProb (acceptedOutput b label decode j) true) =
      ∑ j, b.uAccept j * b.vAccept j * decode (label j) := by
  rw [accepted_sign_weights, accepted_sign_weights]
  unfold signWeight
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp
  ring

end Qatlib.Papers.QGaussProc15.ControlledReadout
