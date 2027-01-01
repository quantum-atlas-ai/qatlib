/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Rotation
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Influence

@[expose] public section

/-!
# The three elementary boundary updates

The diagonal branch retains two coordinates. Each off-diagonal
branch has one independent coordinate with a fixed orientation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Message

namespace Four

variable {A : Type} [Zero A] [Mul A] [Add A] [Sub A] [Neg A]

/-- The diagonal branch, after rotation. -/
def aligned (v : Four A) (f : Field A) : Four A :=
  ⟨f.c*v.a+f.s*v.z,f.c*v.z-f.s*v.a,0,0⟩

/-- A single positive off-diagonal entry. -/
def plus (z : A) : Four A := ⟨0,0,z,z⟩

/-- A single negative off-diagonal entry. -/
def minus (z : A) : Four A := ⟨0,0,z,-z⟩

/-- Read the rotated off-diagonal entry for the positive branch. -/
def pos (v : Four A) (l : A) := plus (l*(v.u+v.d))

/-- Read the rotated off-diagonal entry for the negative branch. -/
def neg (v : Four A) (r : A) := minus (r*(v.u-v.d))

variable (v : Four ℝ) (f : Field ℝ)

/-- Applying an aligned weight preserves the real boundary form. -/
theorem part_aligned :
    Chain.part none (fun x => f.atPair x * v.source x) = (v.aligned f).source := by
  funext x
  rcases x with ⟨(_|_),(_|_)⟩ <;> apply Complex.ext <;>
    simp [Chain.part,key,Field.atPair,source,aligned,Complex.mul_re,Complex.mul_im] <;> ring

theorem part_pos :
    Chain.part (some false) (fun x => f.atPair x * v.source x) = (v.pos (f.l/2)).source := by
  funext x
  rcases x with ⟨(_|_),(_|_)⟩ <;> apply Complex.ext <;>
    simp [Chain.part,key,Field.atPair,source,pos,plus,Complex.mul_re,Complex.mul_im]
  ring

theorem part_neg :
    Chain.part (some true) (fun x => f.atPair x * v.source x) = (v.neg (f.r/2)).source := by
  funext x
  rcases x with ⟨(_|_),(_|_)⟩ <;> apply Complex.ext <;>
    simp [Chain.part,key,Field.atPair,source,neg,minus,Complex.mul_re,Complex.mul_im]
  ring

end Four

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
