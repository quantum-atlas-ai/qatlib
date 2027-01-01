/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Branches

@[expose] public section

/-!
# A single pass for all moments of a prefix

At each node the boundary propagates towards earlier sites. In the
reverse direction a linear functional contracts an unmarked prefix
against any boundary. Combining them at the visited site accounts for
the moment with that one site marked.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

/-- The local rotation and the directed multiplier table. -/
structure Drive (A : Type) where
  /-- Cosine of twice the mixing angle. -/
  c : ℕ → A
  /-- Sine of twice the mixing angle. -/
  s : ℕ → A
  /-- Half of the given number, or an enclosing interval for it. -/
  half : A → A
  /-- The weight at an earlier site due to a later unequal pair. -/
  link : ℕ → ℕ → Bool → Field A

/-- A response to arbitrary unmarked input, and the marked outputs
for the boundary used in this call. -/
structure Frame (A : Type) where
  /-- Coefficients of the unmarked linear functional. -/
  dual : Four A
  /-- Real and imaginary parts of the answer for each possible mark. -/
  entry : ℕ → A × A

variable {A : Type}

namespace Drive

variable [Zero A] [One A] [Mul A] [Add A] [Sub A] [Neg A]

/-- No site remains. Summing the terminal vector reads only its sums. -/
def start : Frame A := ⟨⟨1,0,1,0⟩,fun _ => (0,0)⟩

/-- Combine the three unmarked linear functionals. -/
def back (c s : A) (f : Field A) (l r : A) (x y z : Four A) : Four A :=
  let C := f.c*x.a-f.s*x.z
  let D := f.s*x.a+f.c*x.z
  let L := l*(y.u+y.d)
  let R := r*(z.u-z.d)
  ⟨C,c*D-s*(L-R),L+R,s*D+c*(L-R)⟩

/-- A mark on the current site. -/
def here (w : Four A) (f : Field A) (l r : A) (x y z : Four A) : A × A :=
  let C := f.c*x.a-f.s*x.z
  let D := f.s*x.a+f.c*x.z
  let L := l*(y.u+y.d)
  let R := r*(z.u-z.d)
  (w.z*C-w.a*D,w.u*(L-R)+w.d*(L+R))

/-- Marks strictly before this site receive the sum of the three
contributions computed for that mark by the children. -/
def earlier (x y z : Frame A) (i : ℕ) : A × A :=
  ((x.entry i).1 + (y.entry i).1 + (z.entry i).1,
   (x.entry i).2 + (y.entry i).2 + (z.entry i).2)

/-- Combine all marked and unmarked outputs, creating one new entry. -/
def gather (i : ℕ) (w : Four A) (c s : A) (f : Field A) (l r : A)
    (x y z : Frame A) : Frame A :=
  ⟨back c s f l r x.dual y.dual z.dual, fun j =>
    if j = i then here w f l r x.dual y.dual z.dual else earlier x y z j⟩

variable (D : Drive A)

/-- A nonzero new difference modifies the local fields throughout
the preceding part of the chain, one real product per component pair. -/
def shift (u : ℕ → Field A) (i : ℕ) (b : Bool) (j : ℕ) : Field A :=
  (u j).combine (D.link j i b)

/-- Traverse the three children in the order aligned, positive and
negative. The aligned branch keeps all the earlier fields untouched. -/
def scan : ℕ → (ℕ → Field A) → Four A → Frame A
  | 0,_,_ => start
  | i+1,u,v =>
    let w := v.rotate (D.c i) (D.s i)
    let l := D.half (u i).l
    let r := D.half (u i).r
    let x := scan i u (w.aligned (u i))
    let y := scan i (D.shift u i false) (w.pos l)
    let z := scan i (D.shift u i true) (w.neg r)
    gather i w (D.c i) (D.s i) (u i) l r x y z

end Drive

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
