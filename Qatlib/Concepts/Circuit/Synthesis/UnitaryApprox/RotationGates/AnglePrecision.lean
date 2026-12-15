/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.UnitaryApprox.RotationGates.ComplexSynthesis
public import Qatlib.Foundations.Operator.Norms.OperatorErrors.OperatorError
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.List.Forall2

@[expose] public section

/-!
# Finite angle access for rotation circuits

The encoded angles are integer numerators on a shared dyadic grid. An angle-access certificate
matches the instructions and wires of the exact and encoded words. The Euclidean operator-norm
error is at most the number of instructions times the grid spacing. The same estimate holds up
to the exact global phase, or one can round that phase too at a cost of one extra grid spacing.
Existence via real floor does not supply a bit-complexity bound for extracting angles from a matrix.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.UnitaryApprox.RotationGates

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath (Reg Rz)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.OperatorErrors.OperatorError

/-- The chord distance between scalar phases is bounded by the angle difference. -/
theorem phase_sub_le (s t : ℝ) : ‖phase s - phase t‖ ≤ |s - t| := by
  have he : phase (s - t) * phase t = phase s := by rw [← phase_add, sub_add_cancel]
  rw [← he, ← sub_one_mul, norm_mul, norm_phase, mul_one]
  simpa [phase, mul_comm, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t))

/-- A lifted Z phase gate is Lipschitz in angle in the Euclidean operator norm. -/
theorem wire_rz_sub_le {n : ℕ} (w : Fin n) (s t : ℝ) :
    ‖wireGate n w (Rz s) - wireGate n w (Rz t)‖ ≤ |s - t| := by
  rw [wire_rz_diagonal, wire_rz_diagonal, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2
  intro x
  by_cases h : x w = true
  · simpa [h] using phase_sub_le s t
  · simp [h]

/-- Differences between lifted Y rotations have cosine and sine components along two unitaries. -/
private theorem wire_ry_sub_eq {n : ℕ} (w : Fin n) (s t : ℝ) :
    wireGate n w (ry s) - wireGate n w (ry t) =
      (↑(Real.cos (s / 2) - Real.cos (t / 2)) : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) +
      (↑(Real.sin (s / 2) - Real.sin (t / 2)) : ℂ) • wireGate n w (ry Real.pi) := by
  rw [← wireGate_one n w]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, wireGate_apply]
  split
  · cases x w <;> cases y w <;> simp [ry_apply]
    ring
  · simp

/-- A lifted Y rotation is Lipschitz in angle in the Euclidean operator norm. -/
theorem wire_ry_sub_le {n : ℕ} (w : Fin n) (s t : ℝ) :
    ‖wireGate n w (ry s) - wireGate n w (ry t)‖ ≤ |s - t| := by
  rw [wire_ry_sub_eq]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hcos := Real.abs_cos_sub_cos_le (s / 2) (t / 2)
  have hsin := Real.abs_sin_sub_sin_le (s / 2) (t / 2)
  rw [show s / 2 - t / 2 = (s - t) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    at hcos hsin
  have h₁ := mul_le_of_le_one_right (abs_nonneg (Real.cos (s / 2) - Real.cos (t / 2)))
    (l2_norm_one_le (I := Reg n))
  have h₂ := mul_le_of_le_one_right (abs_nonneg (Real.sin (s / 2) - Real.sin (t / 2)))
    (l2_norm_unitary_le_one (wireGate_unitary n w _ (ry_unitary Real.pi)))
  linarith

/-- Restricting a lifted Y difference to the active control branch does not increase its norm. -/
theorem controlled_ry_sub_le {n : ℕ} (c t : Fin n) (s u : ℝ) :
    ‖controlledRy c t s - controlledRy c t u‖ ≤ |s - u| := by
  let p : Reg n → ℂ := fun x => if x c then 1 else 0
  have hp : ‖Matrix.diagonal p‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro x
    cases h : x c <;> simp [p, h]
  have h : controlledRy c t s - controlledRy c t u =
      Matrix.diagonal p * (wireGate n t (ry s) - wireGate n t (ry u)) := by
    ext x y
    cases hx : x c <;> simp [controlledRy, controlSelect, Matrix.diagonal_mul, p, hx]
  rw [h]
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hp).trans (wire_ry_sub_le t s u))

/-- Replace an instruction's angle while preserving its opcode and wires. -/
def RotationGate.mapAngle {n : ℕ} {A B : Type} (f : A → B) :
    RotationGate n A → RotationGate n B
  | .rz w a => .rz w (f a)
  | .ry w a => .ry w (f a)
  | .cry c t h a => .cry c t h (f a)

/-- Read the parameter of an instruction. -/
def RotationGate.angle {n : ℕ} {A : Type} : RotationGate n A → A
  | .rz _ a | .ry _ a | .cry _ _ _ a => a

/-- Read a signed integer numerator as a dyadic angle with the given fractional bit count. -/
noncomputable def dyadicAngle (bits : ℕ) (k : ℤ) : ℝ := (k : ℝ) / (2 : ℝ) ^ bits

/-- Every real angle has a dyadic code within one grid spacing at each precision. -/
theorem exists_dyadic_angle (bits : ℕ) (a : ℝ) :
    ∃ k : ℤ, |a - dyadicAngle bits k| ≤ 1 / (2 : ℝ) ^ bits := by
  let d := (2 : ℝ) ^ bits
  have hd : 0 < d := by positivity
  refine ⟨⌊a * d⌋, ?_⟩
  change |a - (⌊a * d⌋ : ℝ) / d| ≤ 1 / d
  have hl := Int.floor_le (a * d)
  have hu := Int.lt_floor_add_one (a * d)
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd).2 hl))]
  apply (le_div_iff₀ hd).2
  rw [sub_mul, div_mul_cancel₀ _ hd.ne']
  linarith

/-- An encoded gate supplies the same opcode and wires and an angle within one grid spacing. -/
def GateAngleAccess {n : ℕ} (bits : ℕ) (g : RotationGate n ℝ) (h : RotationGate n ℤ) : Prop :=
  ∃ k : ℤ, h = g.mapAngle (fun _ => k) ∧ |g.angle - dyadicAngle bits k| ≤ 1 / (2 : ℝ) ^ bits

/-- Corresponding instructions with certified angle access differ by at most one grid spacing. -/
theorem gate_angle_error {n bits : ℕ} {g : RotationGate n ℝ} {h : RotationGate n ℤ}
    (ha : GateAngleAccess bits g h) :
    ‖gateMatrix id g - gateMatrix (dyadicAngle bits) h‖ ≤ 1 / (2 : ℝ) ^ bits := by
  obtain ⟨k, rfl, hk⟩ := ha
  cases g with
  | rz w a => exact (wire_rz_sub_le w a (dyadicAngle bits k)).trans hk
  | ry w a => exact (wire_ry_sub_le w a (dyadicAngle bits k)).trans hk
  | cry c t hct a => exact (controlled_ry_sub_le c t a (dyadicAngle bits k)).trans hk

/-- Every real word admits a certified dyadic word of the same length at any precision. -/
theorem exists_word_angle_access {n : ℕ} (bits : ℕ) (gs : List (RotationGate n ℝ)) :
    ∃ hs : List (RotationGate n ℤ), List.Forall₂ (GateAngleAccess bits) gs hs := by
  induction gs with
  | nil => exact ⟨[], .nil⟩
  | cons g gs ih =>
    obtain ⟨k, hk⟩ := exists_dyadic_angle bits g.angle
    obtain ⟨hs, hhs⟩ := ih
    exact ⟨g.mapAngle (fun _ => k) :: hs, .cons ⟨k, rfl, hk⟩ hhs⟩

/-- Certified angle errors accumulate at most linearly in the number of gates, with a per-gate
constant independent of angles, register size, and word length. -/
theorem word_angle_error {n bits : ℕ} {gs : List (RotationGate n ℝ)}
    {hs : List (RotationGate n ℤ)} (ha : List.Forall₂ (GateAngleAccess bits) gs hs) :
    ‖wordMatrix id gs - wordMatrix (dyadicAngle bits) hs‖ ≤ (gs.length : ℝ) / (2 : ℝ) ^ bits := by
  induction ha with
  | nil => simp [wordMatrix]
  | @cons g h gs hs hg _ ih =>
    simp only [wordMatrix, List.length_cons, Nat.cast_add, Nat.cast_one, add_div]
    refine (l2_norm_mul_sub_mul_le _ _ _ _).trans ?_
    have h₁ := mul_le_of_le_one_right (norm_nonneg (wordMatrix id gs - wordMatrix (dyadicAngle bits) hs))
      (l2_norm_unitary_le_one (gate_matrix_unitary id g))
    have h₂ := mul_le_of_le_one_left (norm_nonneg (gateMatrix id g - gateMatrix (dyadicAngle bits) h))
      (l2_norm_unitary_le_one (word_matrix_unitary (dyadicAngle bits) hs))
    linarith [gate_angle_error hg]

/-- Every unitary on a nonempty register admits a dyadic rotation word and a dyadic global phase.
The error budget is one grid spacing per gate plus one for the global phase. -/
theorem unitary_dyadic_rotation_word (n bits : ℕ) (hn : 1 ≤ n) (U : Matrix (Reg n) (Reg n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Reg n) ℂ) :
    ∃ k : ℤ, ∃ hs : List (RotationGate n ℤ),
      hs.length ≤ 4 * (2 ^ (n - 1) * (2 ^ n + 1) * ((2 * n - 1) * (256 * n ^ 2 + 2 * n - 2))) ∧
      ‖U - phase (dyadicAngle bits k) • wordMatrix (dyadicAngle bits) hs‖ ≤
        ((hs.length : ℝ) + 1) / (2 : ℝ) ^ bits := by
  obtain ⟨θ, gs, hg, he⟩ := unitary_rotation_word n hn U hU
  obtain ⟨hs, ha⟩ := exists_word_angle_access bits gs
  obtain ⟨k, hk⟩ := exists_dyadic_angle bits θ
  refine ⟨k, hs, ha.length_eq ▸ hg, ?_⟩
  let A := wordMatrix id gs
  let B := wordMatrix (dyadicAngle bits) hs
  let φ := phase (dyadicAngle bits k)
  have hsplit : U - φ • B = phase θ • (A - B) + (phase θ - φ) • B := by
    rw [he, smul_sub, sub_smul]
    change phase θ • A - φ • B = phase θ • A - phase θ • B + (phase θ • B - φ • B)
    abel
  change ‖U - φ • B‖ ≤ _
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_phase, one_mul, add_div]
  have hphase := (phase_sub_le θ (dyadicAngle bits k)).trans hk
  have hB := l2_norm_unitary_le_one (word_matrix_unitary (dyadicAngle bits) hs)
  have hword := word_angle_error ha
  rw [ha.length_eq] at hword
  exact add_le_add hword ((mul_le_of_le_one_right (norm_nonneg _) hB).trans hphase)

end Qatlib.Concepts.UnitaryApprox.RotationGates
