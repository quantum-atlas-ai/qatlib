/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# A four-angle expression for the central edge of the two-layer tree

The first mixer uses the pair `(u,v) = (cos (2β₁), sin (2β₁))`.
The cost angles give `(s,q) = (sin γ₁, cos γ₁)` and
`(C,S) = (cos γ₂, sin γ₂)`. The last mixer uses
`(x,y) = (cos (2β₂), sin (2β₂))`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric

/-- Coefficient of Z in the effective Y readout on one side. -/
def yDiagonal (v s q C S : ℝ) : ℝ := -v * (C^2 - S^2 * v^2 * s^2 * q^4)

/-- Coefficient of Y in the effective Y readout on one side. -/
def yOff (u s q C S : ℝ) : ℝ := u * ((C*q)^2 + (S*u*s)^2 - 2*C*q*S*s)

/-- Identity coefficient of the effective X readout on one side. -/
def xDiagonal (v s q C S : ℝ) : ℝ := 2*v^2*C*S*s*q^2

/-- Coefficient of X in the effective X readout on one side. -/
def xOff (u s q C S : ℝ) : ℝ := (C*q)^2 + (S*u*s)^2 - 2*C*q*S*u^2*s

/-- The diagonal correlation before the last mixer. -/
def zz (u v s q : ℝ) : ℝ := -2*s*u*v*q^2

/-- The mixed correlation with a single central spin flip. -/
def zy (u v s q C S : ℝ) : ℝ :=
  -s*C*(u * yOff u s q C S + v*q^2 * yDiagonal v s q C S) -
    S * (xDiagonal v s q C S + q * xOff u s q C S)

/-- The correlation with both central spins flipped. -/
def yy (u v s q C S : ℝ) : ℝ := -2*s * yDiagonal v s q C S * yOff u s q C S

/-- The cut indicator is one half of one minus the final correlation. -/
def score (u v s q C S x y : ℝ) : ℝ :=
  (1 - (zz u v s q * x^2 + 2 * zy u v s q C S * x*y + yy u v s q C S * y^2)) / 2

/-- The angle convention of the two-layer circuit. Cost acts before the mixer
in each layer, and index zero denotes the first layer. -/
def atAngles (β γ : Fin 2 → ℝ) : ℝ :=
  score (Real.cos (2*β 0)) (Real.sin (2*β 0)) (Real.sin (γ 0)) (Real.cos (γ 0))
    (Real.cos (γ 1)) (Real.sin (γ 1)) (Real.cos (2*β 1)) (Real.sin (2*β 1))

/-- Stopping the last mixer recovers the one-layer expression, for any second cost. -/
theorem score_stop (u v s q C S : ℝ) : score u v s q C S 1 0 = (1 + 2*s*u*v*q^2) / 2 := by
  simp only [score,zz]
  ring

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric
