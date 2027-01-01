/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagReadout

@[expose] public section

/-!
# One variable phase on the computed target

The last merger of arXiv:2504.01065v1, pp. 5–6, acts on the
all-one predicate after the input flips. Requiring the final channel
to implement the desired phase at even a single angle forces exact
erasure on the whole code. This does not require a choice of feedback
that works simultaneously at other angles.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagPulse

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.MatrixAlgebra.ProjectiveFix
open Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction
open Qatlib.Papers.RiemannQITE25.MainResults.FlagReadout

/-- The desired conditional phase on the two inputs to the last flag. -/
def logical (r : ℝ) : Matrix Pair Pair ℂ :=
  Matrix.diagonal fun x => if x.1 && x.2 then Complex.exp ((r : ℂ) * Complex.I) else 1

/-- The pulse preserves the trace of the recovered state. -/
theorem unitary (r : ℝ) : logical r ∈ Matrix.unitaryGroup Pair ℂ := by
  apply diagonal_mem_unitaryGroup
  intro x
  split <;> simp

/-- The only angle-dependent gate acts on the third wire. -/
theorem transfer (d : Pair → ℂ) (r : ℝ) :
    TensorGate (1 : Matrix Pair Pair ℂ) (Rz r) * code d = code d * logical r := by
  ext ⟨y,b⟩ x
  rw [logical,Matrix.mul_diagonal]
  simp only [Matrix.mul_apply,code,Matrix.of_apply,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte]
  simp only [tensorGate_apply,Rz,Matrix.one_apply,Matrix.diagonal_apply,Prod.mk.injEq]
  split_ifs <;> simp_all [mul_comm]

variable {J : Type*} [Fintype J] {K : J → Readout} {d : Pair → ℂ}

/-- Exact recovery without any assumption on the branch probabilities
is equivalent to correct unconditional implementation of the prescribed
pulse via the one variable-angle gate. -/
theorem exact_iff (r : ℝ) :
    Erases K d ↔ ∀ ρ, kraus (fun j => K j * (TensorGate (1 : Matrix Pair Pair ℂ)
      (Rz r) * code d)) ρ = logical r * ρ * (logical r)ᴴ := by
  let U := logical r
  have hc (ρ : Matrix Pair Pair ℂ) :
      kraus (fun j => K j * (TensorGate (1 : Matrix Pair Pair ℂ) (Rz r) * code d)) ρ =
        kraus (fun j => K j * code d) (U * ρ * Uᴴ) := by
    simp only [transfer,kraus,Matrix.conjTranspose_mul,Matrix.mul_assoc,U]
  simp only [hc]
  constructor
  · exact fun he ρ => he _
  intro he ρ
  have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (unitary r)
  have hi : U * (Uᴴ * ρ * U) * Uᴴ = ρ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
      Matrix.mul_assoc,hu,Matrix.mul_one]
  have h := he (Uᴴ * ρ * U)
  change kraus _ (U * (Uᴴ * ρ * U) * Uᴴ) = U * (Uᴴ * ρ * U) * Uᴴ at h
  rwa [hi] at h

/-- Agreement of the observed output density matrix with the desired
pulse for one specified input state. -/
def CorrectOn (K : J → Readout) (d : Pair → ℂ) (r : ℝ) (ψ : QState Pair) : Prop :=
  kraus (fun j => K j * (TensorGate (1 : Matrix Pair Pair ℂ) (Rz r) * code d))
    (Reflection.outerProduct ψ) =
    logical r * Reflection.outerProduct ψ * (logical r)ᴴ

/-- Testing just the four basis states and the uniform product state
at the prescribed angle is enough to force full channel recovery. -/
theorem five_states (r : ℝ) (hb : ∀ x, CorrectOn K d r (Ket x))
    (hs : CorrectOn K d r (TensorState Plus Plus)) : Erases K d := by
  apply (exact_iff r).mpr
  have hk (x : Pair) : Reflection.outerProduct (Ket x) = Matrix.single x x 1 := by
    ext y z
    by_cases h : x = y
    · subst y
      simp [Reflection.outerProduct_apply,Qatlib.Foundations.PureStateMath.Ket,Matrix.single_apply,
        eq_comm]
    · simp [Reflection.outerProduct_apply,Qatlib.Foundations.PureStateMath.Ket,
        h,Ne.symm h]
  have hn (x : Pair) : TensorState Plus Plus x ≠ 0 := by
    simp [TensorState,Plus,hadamard_apply_false]
  intro ρ
  refine FlagChannel.diagonal_tests (X := Reflection.outerProduct (TensorState Plus Plus))
    (fun x : Pair => if x.1 && x.2 then Complex.exp ((r : ℂ) * Complex.I) else 1)
    ?_ ?_ hs ρ
  · intro x y
    rw [Reflection.outerProduct_apply]
    exact mul_ne_zero (hn _) ((map_ne_zero _).mpr (hn _))
  · intro x
    rw [← hk]
    exact hb x

/-- Even with an arbitrary choice of phases for the AND gate, the
realized branches differ from the same logical pulse only by scalars. -/
theorem branch_pulse (he : Erases K d) (r : ℝ) (j : J) :
    K j * (TensorGate (1 : Matrix Pair Pair ℂ) (Rz r) * code d) =
      amplitude (K j) d • logical r := by
  rw [transfer,← Matrix.mul_assoc,effective he,Matrix.smul_mul,Matrix.one_mul]

end Qatlib.Papers.RiemannQITE25.MainResults.FlagPulse
