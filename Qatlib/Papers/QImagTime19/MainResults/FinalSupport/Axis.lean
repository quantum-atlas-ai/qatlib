/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Setup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A physical projection onto a selected qubit direction

Use one orthonormal frame per qubit. Its first column specifies the
single-site approximation. The other column encodes a set bit
in a purification of the exceptional sites.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

/-- An orthogonal qubit direction of the same length. -/
def other (u : State Bool) (b : Bool) : ℂ :=
  if b then star (amp u false) else -star (amp u true)

/-- The local frame, with the chosen direction indexed by false. -/
def frame (u : State Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun b t => if t then other u b else amp u b

theorem frame_unitary {u : State Bool} (hu : ‖u‖ = 1) :
    frame u ∈ Matrix.unitaryGroup Bool ℂ := by
  have he : ∑ b, amp u b * star (amp u b) = 1 := by
    change inner ℂ u u = _
    rw [inner_self_eq_norm_sq_to_K,hu]
    norm_num
  simp [amp] at he
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, frame, other] <;>
    first | ring1 | linear_combination he

/-- The projector onto the first column. -/
def ray (u : State Bool) := Matrix.vecMulVec (amp u) (star (amp u))

theorem ray_hermitian (u : State Bool) : (ray u).IsHermitian := by
  ext i j
  simp only [ray,Matrix.conjTranspose_apply,Matrix.vecMulVec_apply,Pi.star_apply,star_mul,star_star]

theorem ray_frame (u : State Bool) :
    ray u = frame u * Matrix.diagonal (fun b => if b then 0 else 1) * (frame u)ᴴ := by
  ext x y
  simp [Matrix.mul_apply,frame,ray,Matrix.vecMulVec_apply,amp]

/-- Reindex a two-by-two matrix and insert it on the named site. -/
def wire (i : Fin N) (A : Matrix Bool Bool ℂ) : Matrix (Bits N) (Bits N) ℂ :=
  lift (splitSites {i}) (A.submatrix (oneSite i) (oneSite i))

theorem wire_mul (i : Fin N) (A B : Matrix Bool Bool ℂ) :
    wire i (A * B) = wire i A * wire i B := by
  rw [wire,wire,wire,lift_mul,Matrix.submatrix_mul_equiv]

theorem wire_adjoint (i : Fin N) (A : Matrix Bool Bool ℂ) :
    wire i Aᴴ = (wire i A)ᴴ := by
  rw [wire,wire,lift_adjoint,Matrix.conjTranspose_submatrix]

theorem frame_local (i : Fin N) {u : State Bool} (hu : ‖u‖ = 1) :
    LocalUnitary (splitSites {i}) (wire i (frame u)) := by
  refine ⟨_,?_,rfl⟩
  have ht := frame_unitary hu
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose] at ht ⊢
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,ht,Matrix.submatrix_one_equiv]

theorem wire_ray (i : Fin N) (u : State Bool) :
    wire i (ray u) = wire i (frame u) *
      Matrix.diagonal (fun x : Bits N => if x i then 0 else 1) * (wire i (frame u))ᴴ := by
  rw [ray_frame,wire_mul,wire_mul,wire_adjoint]
  congr 2
  ext x y
  by_cases h : x = y
  · subst y
    simp [wire,splitSites_apply,oneSite]
  · rw [Matrix.diagonal_apply_ne _ h]
    rw [wire,splitSites_apply]
    split
    next he =>
      have hne : x i ≠ y i := by
        intro hh
        apply h
        funext j
        by_cases hj : j = i
        · rwa [hj]
        · exact congrFun he ⟨j,by simpa⟩
      exact Matrix.diagonal_apply_ne (fun b => if b then (0:ℂ) else 1) hne
    rfl

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
