/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Maximum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A polynomial coordinate domain for the exact QAOA phases
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Optimization Real Set
variable {p : ℕ}

/-- Four coordinates per layer. The first bit distinguishes the cost
from the mixer and the second distinguishes sine from cosine. -/
abbrev Coord (p : ℕ) := Bool × Bool × Fin p

/-- Select the cost angle on the true branch and the mixer angle otherwise. -/
def turn (a : Angles p) (cost : Bool) (i : Fin p) : ℝ :=
  if cost then a.2 i else a.1 i

/-- Sines and cosines normalized to the closed unit interval. -/
def encode (a : Angles p) (k : Coord p) : ℝ :=
  let t := turn a k.1 k.2.2
  ((if k.2.1 then sin t else cos t)+1)/2

/-- Recover a signed trigonometric coordinate. -/
def signed (x : Coord p → ℝ) (k : Coord p) : ℝ := 2*x k-1

/-- The two circle equations and the upper semicircle for the mixer. -/
def Admissible (x : Coord p → ℝ) : Prop :=
  (∀ b i, signed x (b,false,i)^2 + signed x (b,true,i)^2 = 1) ∧
  (∀ i, 0 ≤ signed x (false,true,i))

/-- Unit cube on an arbitrary register of real numbers. -/
def Cube {ι : Type} (x : ι → ℝ) := ∀ i, x i ∈ Icc (0 : ℝ) 1

/-- The signed even coordinate is the actual cosine of the control. -/
theorem encode_cos (a : Angles p) (b : Bool) (i : Fin p) :
    signed (encode a) (b,false,i) = cos (turn a b i) := by
  simp only [signed,encode,Bool.false_eq_true,↓reduceIte]
  ring

/-- The signed odd coordinate is the actual sine of the control. -/
theorem encode_sin (a : Angles p) (b : Bool) (i : Fin p) :
    signed (encode a) (b,true,i) = sin (turn a b i) := by
  simp only [signed,encode,↓reduceIte]
  ring

/-- Every control vector has normalized coordinates in the unit cube. -/
theorem encode_cube (a : Angles p) : Cube (encode a) := by
  rintro ⟨b,c,i⟩
  cases c <;> simp only [encode,Bool.false_eq_true,↓reduceIte,Set.mem_Icc] <;>
    constructor <;> linarith [neg_one_le_cos (turn a b i),cos_le_one (turn a b i),
      neg_one_le_sin (turn a b i),sin_le_one (turn a b i)]

/-- Every angle pair allowed in Eq. (8) satisfies the same finite
polynomial constraints, including boundary angles. -/
theorem encode_allowed {a : Angles p} (ha : a ∈ box p) : Admissible (encode a) := by
  constructor
  · intro b i
    rw [encode_cos,encode_sin,cos_sq_add_sin_sq]
  intro i
  rw [encode_sin]
  exact sin_nonneg_of_nonneg_of_le_pi (ha.1.1 i) (ha.2.1 i)

/-- The number of real coordinates depends on depth alone. -/
theorem coordinate_count (p : ℕ) : Fintype.card (Coord p) = 4*p := by
  simp [Coord]
  ring

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
