/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Homogeneous expressions for three pairs of nonnegative coordinates

The three degrees are carried by the type. A mixed-radix index records
the powers of the second coordinate in each pair. The remaining powers
are determined by homogeneity.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric

/-- The degree in each of three pairs of variables. -/
structure Degree where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

/-- Degree of a scalar constant. -/
def zeroDeg : Degree := ⟨0,0,0⟩

/-- Multiplication adds all three degrees. -/
abbrev combine (d e : Degree) : Degree := ⟨d.a+e.a,d.b+e.b,d.c+e.c⟩

/-- Coordinatewise bound for a monomial index. -/
def Within (i d : Degree) : Prop := i.a ≤ d.a ∧ i.b ≤ d.b ∧ i.c ≤ d.c

/-- Distinct indices in the box of degree (36,8,6) occupy distinct slots. -/
def slot (i : Degree) : ℕ := i.a + 37*i.b + 333*i.c

/-- An inverse for a valid slot. -/
def unpack (k : ℕ) : Degree := ⟨k % 37,(k/37) % 9,k/333⟩

/-- Three homogeneous pairs, in the order of the compact chart. -/
structure Coordinates where
  x₀ : ℝ
  x₁ : ℝ
  y₀ : ℝ
  y₁ : ℝ
  z₀ : ℝ
  z₁ : ℝ

/-- Each pair consists of nonnegative numbers and has positive total. -/
def Admissible (p : Coordinates) : Prop :=
  (0 ≤ p.x₀ ∧ 0 ≤ p.x₁ ∧ 0 < p.x₀+p.x₁) ∧
  (0 ≤ p.y₀ ∧ 0 ≤ p.y₁ ∧ 0 < p.y₀+p.y₁) ∧
  (0 ≤ p.z₀ ∧ 0 ≤ p.z₁ ∧ 0 < p.z₀+p.z₁)

/-- The monomial indexed by the three powers of the second coordinates. -/
def mono (p : Coordinates) (d i : Degree) :=
  p.x₀^(d.a-i.a) * p.x₁^i.a *
  (p.y₀^(d.b-i.b) * p.y₁^i.b) * (p.z₀^(d.c-i.c) * p.z₁^i.c)

/-- A typed homogeneous expression using integer coefficients. -/
inductive Form : Degree → Type
  | lit (z : ℤ) : Form zeroDeg
  | low (d : Degree) : Form d
  | high (d : Degree) : Form d
  | add {d} (f g : Form d) : Form d
  | mul {d e} (f : Form d) (g : Form e) : Form (combine d e)

namespace Form

variable {d e : Degree}

/-- Pointwise addition at a fixed degree. -/
instance : Add (Form d) := ⟨Form.add⟩

/-- Multiplication at possibly different degrees. -/
instance : HMul (Form d) (Form e) (Form (combine d e)) := ⟨Form.mul⟩

/-- Evaluation in homogeneous real coordinates. -/
def value (p : Coordinates) : {d : Degree} → Form d → ℝ
  | _,.lit a => a
  | _,.low j => mono p j zeroDeg
  | _,.high j => mono p j j
  | _,.add f g => value p f + value p g
  | _,.mul f g => value p f * value p g

/-- Integer evaluation with the three variables replaced by separated powers. -/
def packed (b : ℕ) : {d : Degree} → Form d → ℤ
  | _,.lit a => a
  | _,.low _ => 1
  | _,.high j => (b : ℤ) ^ slot j
  | _,.add f g => packed b f + packed b g
  | _,.mul f g => packed b f * packed b g

/-- An upper bound for every absolute coefficient before collecting like terms. -/
def mass : {d : Degree} → Form d → ℤ
  | _,.lit a => |a|
  | _,.low _ | _,.high _ => 1
  | _,.add f g => mass f + mass g
  | _,.mul f g => mass f * mass g

end Form

/-- The degree bound is preserved by multiplication. -/
theorem within_combine {i j d e : Degree} (hi : Within i d) (hj : Within j e) :
    Within (combine i j) (combine d e) :=
  ⟨Nat.add_le_add hi.1 hj.1,Nat.add_le_add hi.2.1 hj.2.1,Nat.add_le_add hi.2.2 hj.2.2⟩

/-- Multiplication of homogeneous monomials corresponds to addition of indices. -/
theorem mono_combine (p : Coordinates) {i j d e : Degree} (hi : Within i d) (hj : Within j e) :
    mono p (combine d e) (combine i j) = mono p d i * mono p e j := by
  obtain ⟨h₁,h₂,h₃⟩ := hi
  obtain ⟨h₄,h₅,h₆⟩ := hj
  have hs (a b c f : ℕ) (h : a ≤ c) (k : b ≤ f) :
      c+f-(a+b) = c-a+(f-b) := by omega
  simp only [mono,hs _ _ _ _ h₁ h₄,hs _ _ _ _ h₂ h₅,hs _ _ _ _ h₃ h₆,pow_add]
  ring

/-- The packed integer exponents also add under multiplication. -/
theorem slot_combine (i j : Degree) : slot (combine i j) = slot i + slot j := by
  simp only [slot]
  omega

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric
