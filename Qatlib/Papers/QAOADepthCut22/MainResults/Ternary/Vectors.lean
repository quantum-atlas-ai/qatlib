/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Elementary
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Advance

@[expose] public section

/-!
# Enclosures for the real boundary and the four local multipliers

Only the real operations already present in the ternary transfer are
lifted to intervals. Each component is allowed a distinct radius.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Field

/-- All four real coefficients of a field are enclosed. -/
def Covers (x : Field Ball) (u : Field ℝ) : Prop :=
  x.c.Holds u.c ∧ x.s.Holds u.s ∧ x.l.Holds u.l ∧ x.r.Holds u.r

theorem Covers.combine {x y : Field Ball} {u v : Field ℝ} (hx : x.Covers u) (hy : y.Covers v) :
    (x.combine y).Covers (u.combine v) :=
  ⟨(hx.1.mul hy.1).sub (hx.2.1.mul hy.2.1),(hx.1.mul hy.2.1).add (hx.2.1.mul hy.1),
    hx.2.2.1.mul hy.2.2.1,hx.2.2.2.mul hy.2.2.2⟩

end Field

namespace Four

/-- Use four independent intervals in the real boundary basis. -/
def Covers (x : Four Ball) (u : Four ℝ) : Prop :=
  x.a.Holds u.a ∧ x.z.Holds u.z ∧ x.u.Holds u.u ∧ x.d.Holds u.d

variable {x : Four Ball} {v : Four ℝ} {c s : Ball} {a b : ℝ}

theorem Covers.rotate (hx : x.Covers v) (hc : c.Holds a) (hs : s.Holds b) :
    (x.rotate c s).Covers (v.rotate a b) :=
  ⟨hx.1,(hc.mul hx.2.1).add (hs.mul hx.2.2.2),hx.2.2.1,
   (hc.mul hx.2.2.2).sub (hs.mul hx.2.1)⟩

theorem Covers.aligned (hx : x.Covers v) {y : Field Ball} {f : Field ℝ} (hf : y.Covers f) :
    (x.aligned y).Covers (v.aligned f) :=
  ⟨(hf.1.mul hx.1).add (hf.2.1.mul hx.2.1),(hf.1.mul hx.2.1).sub (hf.2.1.mul hx.1),
    Ball.holds_zero,Ball.holds_zero⟩

theorem covers_plus (hc : c.Holds a) : (Four.plus c).Covers (Four.plus a) :=
  ⟨Ball.holds_zero,Ball.holds_zero,hc,hc⟩

theorem Covers.pos (hx : x.Covers v) (hc : c.Holds a) :
    (x.pos c).Covers (v.pos a) :=
  covers_plus (hc.mul (hx.2.2.1.add hx.2.2.2))

theorem Covers.neg (hx : x.Covers v) (hc : c.Holds a) :
    (x.neg c).Covers (v.neg a) :=
  let h := hc.mul (hx.2.2.1.sub hx.2.2.2)
  ⟨Ball.holds_zero,Ball.holds_zero,h,h.neg⟩

end Four

namespace Frame

/-- Componentwise enclosure of a computed complex pair. -/
def Pair (x : Ball × Ball) (y : ℝ × ℝ) : Prop :=
  x.1.Holds y.1 ∧ x.2.Holds y.2

/-- Enclose the unmarked dual and every marked entry before t. -/
def Covers (x : Frame Ball) (t : ℕ) (v : Frame ℝ) : Prop :=
  x.dual.Covers v.dual ∧ ∀ i < t, Pair (x.entry i) (v.entry i)

end Frame

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
