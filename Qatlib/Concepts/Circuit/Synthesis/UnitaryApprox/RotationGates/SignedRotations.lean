/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates
public import Qatlib.Concepts.Linear.Access.MatrixAccess.KnownFrameSynth.KnownQubitEuler

@[expose] public section

/-!
# Signed qubit rotations and their controlled lifts

The basis is ordered `false, true`. The Y rotation has first column
`(cos (θ/2), sin (θ/2))` and a negative upper-right entry. The phase gate
uses the convention `diag(1, exp(iθ))`. A controlled rotation acts on the
`true` control branch and leaves the other branch and spectator wires unchanged.

The sign agrees with [BartheEtAl2025], Appendix D.1. The Born column supplies the signed
completion needed for the velocity flip in [ClaudonPiquemalMonmarche2025], Supplementary
Information, Eq. (128).
-/

set_option autoImplicit false

namespace Qatlib.Concepts.UnitaryApprox.RotationGates

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-- The signed half-angle Y rotation on the ordered Boolean basis. -/
noncomputable def ry (θ : ℝ) : Matrix Bool Bool ℂ := qubitEulerRotation (-θ)

/-- The signed Y rotation has cosine diagonal and opposite sine off-diagonals. -/
theorem ry_apply (θ : ℝ) (i j : Bool) :
    ry θ i j = if i = j then (Real.cos (θ / 2) : ℂ)
      else if i then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ) := by
  have h : -θ / 2 = -(θ / 2) := by ring
  cases i <;> cases j <;> simp [ry, qubitEulerRotation_apply, h]

/-- The signed Y rotation is unitary at every real angle. -/
theorem ry_unitary (θ : ℝ) : ry θ ∈ Matrix.unitaryGroup Bool ℂ :=
  qubitEulerRotation_unitary (-θ)

/-- The first-column Born probabilities of the signed rotation are cosine squared and sine squared. -/
theorem ry_born_zero (θ : ℝ) :
    ‖ry θ false false‖ ^ 2 = Real.cos (θ / 2) ^ 2 ∧
      ‖ry θ true false‖ ^ 2 = Real.sin (θ / 2) ^ 2 := by
  rw [ry_apply, ry_apply]
  change ‖(↑(Real.cos (θ / 2)) : ℂ)‖ ^ 2 = _ ∧ ‖(↑(Real.sin (θ / 2)) : ℂ)‖ ^ 2 = _
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, and_self]

/-- For any flip probability `p` in `[0,1]`, there is a signed Y rotation whose first column
has Born probabilities `1 - p` and `p` on the two basis states. -/
theorem exists_ry_of_flip_probability (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ θ : ℝ, ‖ry θ false false‖ ^ 2 = 1 - p ∧ ‖ry θ true false‖ ^ 2 = p := by
  let a := Real.arccos (Real.sqrt (1 - p))
  have ha : ‖ry (2 * a) false false‖ ^ 2 = Real.cos a ^ 2 ∧
      ‖ry (2 * a) true false‖ ^ 2 = Real.sin a ^ 2 := by
    simpa only [show 2 * a / 2 = a by ring] using ry_born_zero (2 * a)
  have hs := Real.sq_sqrt (sub_nonneg.mpr hp')
  have hle : Real.sqrt (1 - p) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1 - p ≤ 1 by linarith)
  have hc : Real.cos a = Real.sqrt (1 - p) :=
    Real.cos_arccos (by linarith [Real.sqrt_nonneg (1 - p)]) hle
  refine ⟨2 * a, ha.1.trans (by rw [hc, hs]), ha.2.trans ?_⟩
  linarith [Real.sin_sq_add_cos_sq a, congrArg (fun x : ℝ => x ^ 2) hc]

/-- Select a register operator by the output control bit. In use, both branches preserve that bit. -/
def controlSelect {n : ℕ} (c : Fin n) (A B : Matrix (Reg n) (Reg n) ℂ) :
    Matrix (Reg n) (Reg n) ℂ := Matrix.of fun x y => if x c then A x y else B x y

/-- A gate lifted to a different wire preserves the control bit. -/
theorem wireGate_zero_of_bit_ne {n : ℕ} {c t : Fin n} (hct : c ≠ t)
    (U : Matrix Bool Bool ℂ) {x y : Reg n} (h : x c ≠ y c) : wireGate n t U x y = 0 := by
  rw [wireGate_apply, ite_eq_right (fun he => h (he c hct))]

/-- Selecting two copies of the same operator gives that operator. -/
theorem control_select_same {n : ℕ} (c : Fin n) (A : Matrix (Reg n) (Reg n) ℂ) :
    controlSelect c A A = A := by ext x y; simp [controlSelect]

/-- Multiplication of control-preserving operators takes place separately in each branch. -/
theorem control_select_mul {n : ℕ} (c : Fin n) (A B C D : Matrix (Reg n) (Reg n) ℂ)
    (hA : ∀ x y, x c ≠ y c → A x y = 0) (hB : ∀ x y, x c ≠ y c → B x y = 0) :
    controlSelect c A B * controlSelect c C D = controlSelect c (A * C) (B * D) := by
  ext x y
  simp only [Matrix.mul_apply, controlSelect, Matrix.of_apply]
  cases hx : x c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    apply Finset.sum_congr rfl <;> intro k _ <;> cases hk : k c <;> simp [hk, hA, hB, hx]

/-- Adjoints act independently on the two control-preserving branches. -/
theorem control_select_adjoint {n : ℕ} (c : Fin n) (A B : Matrix (Reg n) (Reg n) ℂ)
    (hA : ∀ x y, x c ≠ y c → A x y = 0) (hB : ∀ x y, x c ≠ y c → B x y = 0) :
    (controlSelect c A B)ᴴ = controlSelect c Aᴴ Bᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, controlSelect, Matrix.of_apply]
  cases hx : x c <;> cases hy : y c <;> simp [hx, hy, hA, hB]

/-- The signed Y rotation on `t`, enabled when `c` is `true`. -/
noncomputable def controlledRy {n : ℕ} (c t : Fin n) (θ : ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  controlSelect c (wireGate n t (ry θ)) 1

/-- A controlled rotation on distinct wires is unitary. -/
theorem controlled_ry_unitary {n : ℕ} {c t : Fin n} (hct : c ≠ t) (θ : ℝ) :
    controlledRy c t θ ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  have hA := wireGate_unitary n t (ry θ) (ry_unitary θ)
  have h₀ : ∀ x y : Reg n, x c ≠ y c → (1 : Matrix (Reg n) (Reg n) ℂ) x y = 0 :=
    fun x y h => Matrix.one_apply_ne (fun he => h (congrFun he c))
  have h₁ := fun x y h => wireGate_zero_of_bit_ne hct (ry θ) (x := x) (y := y) h
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, controlledRy,
    control_select_adjoint c _ _ h₁ h₀, control_select_mul c _ _ _ _ h₁ h₀,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hA,
    Matrix.conjTranspose_one, mul_one, control_select_same]

/-- A rotation instruction on a Boolean register. A controlled instruction uses distinct wires. -/
inductive RotationGate (n : ℕ) (Angle : Type) where
  | rz (wire : Fin n) (angle : Angle)
  | ry (wire : Fin n) (angle : Angle)
  | cry (control target : Fin n) (distinct : control ≠ target) (angle : Angle)

/-- Interpret an instruction via a real angle evaluator. -/
noncomputable def gateMatrix {n : ℕ} {Angle : Type} (value : Angle → ℝ) :
    RotationGate n Angle → Matrix (Reg n) (Reg n) ℂ
  | .rz w a => wireGate n w (Rz (value a))
  | .ry w a => wireGate n w (ry (value a))
  | .cry c t _ a => controlledRy c t (value a)

/-- Every instruction denotes a unitary, including when its angle comes from a finite encoding. -/
theorem gate_matrix_unitary {n : ℕ} {Angle : Type} (value : Angle → ℝ) (g : RotationGate n Angle) :
    gateMatrix value g ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  cases g with
  | rz w a => exact wireGate_unitary n w _ (rz_unitary (value a))
  | ry w a => exact wireGate_unitary n w _ (ry_unitary (value a))
  | cry c t h a => exact controlled_ry_unitary h (value a)

/-- Interpret a word with the first listed instruction acting first. -/
noncomputable def wordMatrix {n : ℕ} {Angle : Type} (value : Angle → ℝ) :
    List (RotationGate n Angle) → Matrix (Reg n) (Reg n) ℂ
  | [] => 1
  | g :: gs => wordMatrix value gs * gateMatrix value g

/-- Appending words composes their matrices in chronological order. -/
theorem word_matrix_append {n : ℕ} {Angle : Type} (value : Angle → ℝ)
    (gs hs : List (RotationGate n Angle)) :
    wordMatrix value (gs ++ hs) = wordMatrix value hs * wordMatrix value gs := by
  induction gs with
  | nil => simp [wordMatrix]
  | cons g gs ih => simp [wordMatrix, ih, mul_assoc]

/-- Every rotation word acts unitarily on the full register. -/
theorem word_matrix_unitary {n : ℕ} {Angle : Type} (value : Angle → ℝ)
    (gs : List (RotationGate n Angle)) : wordMatrix value gs ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  induction gs with
  | nil => exact (Matrix.unitaryGroup (Reg n) ℂ).one_mem
  | cons g gs ih => exact (Matrix.unitaryGroup (Reg n) ℂ).mul_mem ih (gate_matrix_unitary value g)

end Qatlib.Concepts.UnitaryApprox.RotationGates
