/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Interaction
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Descent

@[expose] public section

/-!
# Real coefficient tables for the three branches

For an aligned pair only a phase and its conjugate are needed. For
a mismatched pair the two orientations have real positive weights.
All products of local fields preserve this four-real representation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Message

/-- Real and imaginary parts of the aligned phase, followed by the
two weights of the mismatched orientations. -/
structure Field (A : Type) where
  /-- Real part on the aligned pair. -/
  c : A
  /-- Imaginary part on the positive aligned pair. -/
  s : A
  /-- Weight on the positive difference. -/
  l : A
  /-- Weight on the negative difference. -/
  r : A

namespace Field

/-- Multiplication of fields, expressed using real arithmetic only. -/
def combine {A : Type} [Mul A] [Add A] [Sub A] (f g : Field A) : Field A :=
  ⟨f.c*g.c-f.s*g.s,f.c*g.s+f.s*g.c,f.l*g.l,f.r*g.r⟩

/-- Restore the appropriate complex or real component of a field. -/
def atPair (f : Field ℝ) : Site → ℂ
  | (false,false) => ⟨f.c,f.s⟩
  | (true,true) => ⟨f.c,-f.s⟩
  | (false,true) => f.l
  | (true,false) => f.r

theorem combine_eq (f g : Field ℝ) (x : Site) :
    (f.combine g).atPair x = f.atPair x * g.atPair x := by
  rcases x with ⟨(_|_),(_|_)⟩ <;> apply Complex.ext <;>
    simp [combine,atPair,Complex.mul_re,Complex.mul_im]
  ring

/-- The neutral aligned phase and the common Gaussian factor at a site. -/
def decay (g : ℝ) : Field ℝ := ⟨1,0,Real.exp (-(2*g^2)),Real.exp (-(2*g^2))⟩

/-- One interaction field. The imaginary part of the matrix element
determines the aligned phase and its real part sets the two other weights. -/
def coupling (a b : ℝ) : Field ℝ :=
  ⟨Real.cos b,Real.sin b,Real.exp a,Real.exp (-a)⟩

end Field

namespace Input

variable (P : Input)

/-- The multiplier induced at i by an unmatched site j. The Boolean
records the forward bit at j. -/
def influence (i j : ℕ) (b : Bool) : Field ℝ :=
  let k := (if b then 4 else -4) * P.gamma i * P.gamma j
  Field.coupling (k * (P.matrix i j).re) (k * (P.matrix i j).im)

/-- Replace only the local factors by the specified fields. -/
def tilt (u : ℕ → Field ℝ) : Chain :=
  { P.chain with single := fun i => (u i).atPair }

/-- The starting table, before any pair is removed. -/
def initial (i : ℕ) := Field.decay (P.gamma i)

theorem tilt_initial : P.tilt P.initial = P.chain := by
  have h : (fun i => (P.initial i).atPair) = P.chain.single := by
    funext i x
    rcases x with ⟨(_|_),(_|_)⟩ <;>
      simp [initial,Field.decay,Field.atPair,chain,zz,sgn,-Complex.ofReal_exp] <;> try rfl
    all_goals
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
  unfold tilt
  rw [h]

end Input

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
