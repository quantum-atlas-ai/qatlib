/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Formula
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Chart

@[expose] public section

/-!
# The cleared determinant and its sign invariants

Only the six squared circle coordinates and two signed products survive
in the determinant. This identity justifies the four sign choices.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric

/-- The scaled determinant expressed in terms of the six squares and
the signed products suv and sqCS. -/
def reduced (s₂ q₂ u₂ v₂ c₂ d₂ p r : ℝ) :=
  let G := c₂ - d₂*v₂*s₂*q₂^2
  let H := c₂*q₂ + d₂*u₂*s₂ - 2*r
  let K := c₂*q₂ + d₂*u₂*s₂ - 2*r*u₂
  let F := u₂*H - v₂*q₂*G + 2*v₂*d₂*q₂
  (5119-20000*p*q₂)*(5119+20000*p*G*H) -
    100000000*(s₂*c₂*F^2+2*r*F*K+q₂*d₂*K^2)

/-- Determinant of the shifted matrix in the original coordinates. -/
def shifted (u v s q C S : ℝ) :=
  (5119+10000*zz u v s q) * (5119+10000*yy u v s q C S) -
    (10000*zy u v s q C S)^2

/-- The coefficient of the mixed term changes sign under global flips,
but its square depends only on the indicated invariant products. -/
theorem shifted_eq (u v s q C S : ℝ) :
    shifted u v s q C S =
      reduced (s^2) (q^2) (u^2) (v^2) (C^2) (S^2) (s*u*v) (s*q*C*S) := by
  simp only [shifted,reduced,zz,yy,zy,yDiagonal,yOff,xDiagonal,xOff]
  ring

/-- Homogeneous numerator before inserting the first cost chart. -/
def numerator (σ a g E y Y z Z : ℝ) :=
  let L := y^2+Y^2
  let R := z^2+Z^2
  let e3 := E^2*E
  let e6 := e3^2
  let G := z^2 * L * e6 - Z^2 * Y^2 * a^2 * (g^2)^2
  let H := z^2 * g^2 * L + Z^2 * y^2 * a^2 - z*Z*g*a*L*2
  let K := z^2 * g^2 * L + Z^2 * y^2 * a^2 - z*Z*g*a*y^2*2
  let A := a*y*Y*g^2*(-2*σ)
  let D := a*y*Y*G*H*(2*σ)
  let B := a*z*(y^2*H*e6 - Y^2*g^2*G) + Z*(Y^2*z*Z*a*g^2*2 + g*K)*e6*L
  (e3*L*5119 + A*10000) * (e6*e3*L^2*L*R^2*5119 + D*10000) * e6 * R -
    B^2*100000000

/-- The scalar coordinates used in the integer certificate. -/
theorem homogeneous_eq (σ ρ : ℝ) (p : Coordinates) :
    homogeneous σ ρ p =
    let a := p.x₁*(p.x₀+p.x₁)*2
    let g := p.x₀^2+p.x₀*p.x₁*2
    let E := g+p.x₁^2*2
    numerator σ a g E p.y₀ p.y₁ p.z₀ (p.z₁*ρ) := rfl

/-- The first chart contributes just the positive eighteenth power of
the common denominator once the other pairs are normalized. -/
theorem clear_denominator (σ E u v s q C S : ℝ) (hu : u^2+v^2 = 1) (hc : C^2+S^2 = 1) :
    numerator σ (s*E) (q*E) E u v C S =
      E^18 * reduced (s^2) (q^2) (u^2) (v^2) (C^2) (S^2) (σ*s*u*v) (s*q*C*S) := by
  simp only [numerator,hu,hc,reduced,one_pow,mul_one]
  ring

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric
