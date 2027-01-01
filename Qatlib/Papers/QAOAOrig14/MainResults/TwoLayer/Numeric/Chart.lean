/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Collect

@[expose] public section

/-!
# The homogeneous integer determinant on one projective chart

The first cost sine uses a rational half-angle chart. Only squared
coordinates and products occur for the other two angle pairs. Every
change of scale is homogeneous and all denominators are positive.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric

/-- The two rows of a nonnegative integer change of homogeneous coordinates. -/
structure Window where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

/-- The identity coordinate map. -/
def whole : Window := ⟨1,0,0,1⟩

/-- A window in each of three projective parameters. -/
structure Cell where
  x : Window
  y : Window
  z : Window

/-- The complete chart. -/
def entire : Cell := ⟨whole,whole,whole⟩

/-- Image of a point under the three interval maps. -/
def image (k : Cell) (p : Coordinates) : Coordinates where
  x₀ := p.x₀*k.x.a+p.x₁*k.x.b
  x₁ := p.x₀*k.x.c+p.x₁*k.x.d
  y₀ := p.y₀*k.y.a+p.y₁*k.y.b
  y₁ := p.y₀*k.y.c+p.y₁*k.y.d
  z₀ := p.z₀*k.z.a+p.z₁*k.z.b
  z₁ := p.z₀*k.z.c+p.z₁*k.z.d

namespace Form

variable {d : Degree}

/-- Integer scaling does not change the degree. -/
def times (a : ℤ) (f : Form d) : Form d := f * lit a

/-- Homogeneous differences. -/
instance : Sub (Form d) := ⟨fun f g => f + times (-1) g⟩

/-- One row of a window as a homogeneous expression. -/
def line (d : Degree) (a b : ℕ) : Form d := times a (low d) + times b (high d)

/-- Square a typed homogeneous expression. -/
def sq (f : Form d) := f * f

/-- The first homogeneous pair carries the first cost angle. -/
abbrev first : Degree := ⟨1,0,0⟩

/-- The second homogeneous pair carries the first mixer. -/
abbrev second : Degree := ⟨0,1,0⟩

/-- The third homogeneous pair carries the second cost angle. -/
abbrev third : Degree := ⟨0,0,1⟩

/-- Add homogeneous forms sharing a degree. -/
def plus (f g : Form d) := f + g

/-- Subtract homogeneous forms sharing a degree. -/
def minus (f g : Form d) := f - g

local infixl:65 " ⊞ " => plus
local infixl:65 " ⊟ " => minus

/-- The determinant of the correlation matrix shifted by 5119/10000,
after clearing denominators. The signs distinguish the four charts. -/
def determinant (σ ρ : ℤ) (k : Cell) : Form top :=
  let x := line first k.x.a k.x.b
  let X := line first k.x.c k.x.d
  let y := line second k.y.a k.y.b
  let Y := line second k.y.c k.y.d
  let z := line third k.z.a k.z.b
  let Z := times ρ (line third k.z.c k.z.d)
  let a := times 2 (X*(x+X))
  let g := sq x ⊞ times 2 (x*X)
  let E := g ⊞ times 2 (sq X)
  let L := sq y ⊞ sq Y
  let R := sq z ⊞ sq Z
  let e3 := sq E * E
  let e6 := sq e3
  let G := sq z * L * e6 ⊟ sq Z * sq Y * sq a * sq (sq g)
  let H := sq z * sq g * L ⊞ sq Z * sq y * sq a ⊟ times 2 (z*Z*g*a*L)
  let K := sq z * sq g * L ⊞ sq Z * sq y * sq a ⊟ times 2 (z*Z*g*a*sq y)
  let A := times (-2*σ) (a*y*Y*sq g)
  let D := times (2*σ) (a*y*Y*G*H)
  let B := a*z*(sq y*H*e6 ⊟ sq Y*sq g*G) ⊞ Z*(times 2 (sq Y*z*Z*a*sq g) ⊞ g*K)*e6*L
  (times 5119 (e3*L) ⊞ times 10000 A) *
    (times 5119 (e6*e3*sq L*L*sq R) ⊞ times 10000 D) * e6 * R ⊟
    times 100000000 (sq B)

end Form

/-- Real homogeneous determinant in the unsplit chart. -/
def homogeneous (σ ρ : ℝ) (p : Coordinates) : ℝ :=
  let x := p.x₀
  let X := p.x₁
  let y := p.y₀
  let Y := p.y₁
  let z := p.z₀
  let Z := p.z₁*ρ
  let a := X*(x+X)*2
  let g := x^2 + x*X*2
  let E := g + X^2*2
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

namespace Form

variable {d e : Degree}

private theorem val_add (p : Coordinates) (f g : Form d) :
    (f+g).value p = f.value p + g.value p := rfl

private theorem val_mul (p : Coordinates) (f : Form d) (g : Form e) :
    (f*g).value p = f.value p * g.value p := rfl

private theorem val_times (p : Coordinates) (a : ℤ) (f : Form d) :
    (times a f).value p = f.value p * a := rfl

private theorem val_sub (p : Coordinates) (f g : Form d) :
    (f-g).value p = f.value p - g.value p := by
  change (f + times (-1) g).value p = _
  simp [val_add,val_times,sub_eq_add_neg]

private theorem val_sq (p : Coordinates) (f : Form d) : (sq f).value p = (f.value p)^2 := by
  rw [sq,val_mul,pow_two]

private theorem val_first (p : Coordinates) (a b : ℕ) :
    (line first a b).value p = p.x₀*a + p.x₁*b := by
  simp [line,val_times,value,mono,first,zeroDeg]

private theorem val_second (p : Coordinates) (a b : ℕ) :
    (line second a b).value p = p.y₀*a + p.y₁*b := by
  simp [line,val_times,value,mono,second,zeroDeg]

private theorem val_third (p : Coordinates) (a b : ℕ) :
    (line third a b).value p = p.z₀*a + p.z₁*b := by
  simp [line,val_times,value,mono,third,zeroDeg]

/-- Evaluation of the typed expression agrees with the real determinant
on the image of the leaf window. -/
theorem determinant_value (σ ρ : ℤ) (k : Cell) (p : Coordinates) :
    (determinant σ ρ k).value p = homogeneous σ ρ (image k p) := by
  simp only [determinant,plus,minus,val_times,val_add,val_mul,val_sq,val_sub,val_first,val_second,
    val_third,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,homogeneous,image]

end Form

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric
