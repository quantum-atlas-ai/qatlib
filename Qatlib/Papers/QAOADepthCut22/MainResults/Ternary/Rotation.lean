/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Fields

@[expose] public section

/-!
# A real representation of four complex boundary amplitudes

The odd initial boundary consists of the two diagonal amplitudes
1/2 and −1/2. In a sum-and-difference basis a real rotation connects
the diagonal and off-diagonal differences.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Message

/-- Four real boundary coordinates. The diagonal sum and the two
off-diagonal coordinates are measured in units of i. -/
structure Four (A : Type) where
  /-- Diagonal sum. -/
  a : A
  /-- Diagonal difference. -/
  z : A
  /-- Off-diagonal sum. -/
  u : A
  /-- Off-diagonal difference. -/
  d : A

namespace Four

/-- Restore the four amplitudes represented by a real boundary. -/
def source (v : Four ℝ) : Site → ℂ
  | (false,false) => ⟨v.z/2,v.a/2⟩
  | (true,true) => ⟨-v.z/2,v.a/2⟩
  | (false,true) => ⟨0,(v.u+v.d)/2⟩
  | (true,false) => ⟨0,(v.u-v.d)/2⟩

/-- The two nontrivial coordinates after the mixing step. -/
def rotate {A : Type} [Mul A] [Add A] [Sub A] (v : Four A) (c s : A) : Four A :=
  ⟨v.a,c*v.z+s*v.d,v.u,c*v.d-s*v.z⟩

private theorem rotation_raw (v : Four ℝ) (b : ℝ) (x : Site) :
    let c := Real.cos b
    let s := Real.sin b
    ∑ y, mix b x y * v.source y =
      (Four.mk ((s^2+c^2)*v.a) ((c^2-s^2)*v.z+(2*s*c)*v.d) ((s^2+c^2)*v.u)
        ((c^2-s^2)*v.d-(2*s*c)*v.z)).source x := by
  intro c s
  rcases x with ⟨(_|_),(_|_)⟩ <;> apply Complex.ext <;>
    simp [Fintype.sum_prod_type,mix,q,source,Complex.mul_re,Complex.mul_im,c,s,
      -Real.sin_sq_add_cos_sq,-Complex.ofReal_sin,-Complex.ofReal_cos] <;> ring

/-- Applying both original mixers is a rotation through twice the
mixing angle. This includes the two factors of one half in the basis change. -/
theorem rotation (v : Four ℝ) (b : ℝ) (x : Site) :
    ∑ y, mix b x y * v.source y =
      (v.rotate (Real.cos (2*b)) (Real.sin (2*b))).source x := by
  have hcos : Real.cos (2*b) = Real.cos b ^ 2 - Real.sin b ^ 2 := by
    rw [two_mul,Real.cos_add]
    ring
  rw [rotation_raw]
  simp only [Real.sin_sq_add_cos_sq,one_mul,hcos,Real.sin_two_mul]
  rfl

end Four

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
