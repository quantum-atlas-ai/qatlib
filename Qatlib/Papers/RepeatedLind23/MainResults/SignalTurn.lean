/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CirclePair

@[expose] public section

/-!
# Single-qubit rotations for polynomial degree reduction

The bottom or top coefficient vector can vanish. Both cases are handled
before normalizing the rotation, including a zero at each end.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Matrix
open scoped ComplexConjugate

/-- A unit column specifies a special unitary matrix on a single bit. -/
abbrev Turn := {r : ℂ × ℂ // UnitPair r.1 r.2}

/-- First amplitude of a rotation. -/
abbrev left (r : Turn) := r.val.1

/-- Second amplitude of a rotation. -/
abbrev right (r : Turn) := r.val.2

/-- Rotation whose first column is the prescribed normalized vector. -/
def rotation (r : Turn) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i then (if j then conj (left r) else right r)
    else (if j then -conj (right r) else left r)

/-- The elementary rotations are unitary on both control branches. -/
theorem rotation_unitary (r : Turn) : rotation r ∈ Matrix.unitaryGroup _ ℂ := by
  have h : conj (left r) * left r + conj (right r) * right r = 1 := r.property
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  ext i j
  cases i <;> cases j <;>
    simp [rotation,Matrix.mul_apply,Matrix.conjTranspose_apply] <;>
      first | (ring; done) | linear_combination h

private theorem normalize (x y : ℂ) (h : ¬ (x = 0 ∧ y = 0)) :
    ∃ c : ℂ, UnitPair (c * x) (c * y) := by
  let a := ‖x‖ ^ 2 + ‖y‖ ^ 2
  have ha : 0 < a := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => h ⟨hx,hy⟩
      unfold a
      positivity
    · unfold a
      positivity
  let t := Real.sqrt a
  have ht : (t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ha).ne'
  have he : conj x * x + conj y * y = (t : ℂ) ^ 2 := by
    rw [← Complex.normSq_eq_conj_mul_self,← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add,← Complex.ofReal_pow, show t ^ 2 = a from Real.sq_sqrt ha.le]
  refine ⟨(t : ℂ)⁻¹,?_⟩
  unfold UnitPair
  rw [map_mul,map_mul,map_inv₀,Complex.conj_ofReal]
  field_simp
  linear_combination he

/-- Given orthogonal endpoint vectors, select a rotation making the upper
leading term and the lower constant term vanish in the inverse coordinates. -/
theorem turn_exists (x y u v : ℂ) (h : conj x * u + conj y * v = 0) :
    ∃ r : Turn, conj (left r) * u + conj (right r) * v = 0 ∧
      left r * y - right r * x = 0 := by
  by_cases h₀ : x = 0 ∧ y = 0
  · obtain ⟨rfl,rfl⟩ := h₀
    by_cases h₁ : -conj v = 0 ∧ conj u = 0
    · have : u = 0 ∧ v = 0 := by simp at h₁; exact h₁.symm
      obtain ⟨rfl,rfl⟩ := this
      exact ⟨⟨(1,0),by simp [UnitPair]⟩,by simp,by simp⟩
    obtain ⟨c,hc⟩ := normalize _ _ h₁
    refine ⟨⟨(c * -conj v,c * conj u),hc⟩,?_,by simp⟩
    simp only [left,right,map_mul,map_neg,Complex.conj_conj]
    ring
  obtain ⟨c,hc⟩ := normalize _ _ h₀
  refine ⟨⟨(c*x,c*y),hc⟩,?_,?_⟩
  · simp only [left,right,map_mul]
    linear_combination conj c * h
  · simp only [left,right]
    ring

/-- The inverse rotation preserves the joint squared amplitude. -/
theorem unrotate (r : Turn) {x y : ℂ} (h : UnitPair x y) :
    UnitPair (conj (left r) * x + conj (right r) * y) (left r * y - right r * x) := by
  have hu : conj (left r) * left r + conj (right r) * right r = 1 := r.property
  unfold UnitPair at h ⊢
  rw [map_add,map_mul,map_mul,map_sub,map_mul,map_mul,Complex.conj_conj,Complex.conj_conj]
  linear_combination (conj x*x+conj y*y) * hu + h

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
