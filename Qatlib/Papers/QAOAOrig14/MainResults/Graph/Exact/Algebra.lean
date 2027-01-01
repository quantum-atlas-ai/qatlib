/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Coordinates
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

/-!
# Rational polynomial arithmetic on physical control functions
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Optimization MvPolynomial
variable {p : ℕ}

/-- Real functions of the physical phases represented by one rational
polynomial on the normalized coordinates. -/
def RealExpr (f : Angles p → ℝ) : Prop :=
  ∃ P : MvPolynomial (Coord p) ℚ, ∀ a, aeval (encode a) P = f a

/-- A complex expression is represented by two rational polynomials. -/
def ComplexExpr (f : Angles p → ℂ) : Prop :=
  RealExpr (fun a => (f a).re) ∧ RealExpr (fun a => (f a).im)

namespace RealExpr
variable {f g : Angles p → ℝ}

/-- Constant rational factors are available to the symbolic circuit. -/
theorem rat (q : ℚ) : RealExpr (fun _ : Angles p => (q : ℝ)) :=
  ⟨C q,fun _ => by rw [aeval_C];rfl⟩

/-- Add two real polynomials. -/
theorem add (hf : RealExpr f) (hg : RealExpr g) : RealExpr (fun a => f a + g a) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P+Q,fun a => by rw [map_add,hP,hQ]⟩

/-- Subtract two real polynomials. -/
theorem sub (hf : RealExpr f) (hg : RealExpr g) : RealExpr (fun a => f a - g a) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P-Q,fun a => by rw [map_sub,hP,hQ]⟩

/-- Negation preserves the rational coefficient ring. -/
theorem neg (hf : RealExpr f) : RealExpr (fun a => -f a) := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨-P,fun a => by rw [map_neg,hP]⟩

/-- Multiply two real polynomials. -/
theorem mul (hf : RealExpr f) (hg : RealExpr g) : RealExpr (fun a => f a * g a) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P*Q,fun a => by rw [map_mul,hP,hQ]⟩

/-- A signed coordinate is an affine polynomial. -/
theorem component (k : Coord p) :
    RealExpr (fun a => signed (encode a) k) :=
  ⟨2*X k-1,fun a => by rw [map_sub,map_mul,map_ofNat,map_one,aeval_X];rfl⟩

/-- Physical cosines have affine expressions in the code. -/
theorem cos (b : Bool) (i : Fin p) :
    RealExpr (fun a => Real.cos (turn a b i)) := by
  simpa only [encode_cos] using component (b,false,i)

/-- Physical sines have affine expressions in the code. -/
theorem sin (b : Bool) (i : Fin p) :
    RealExpr (fun a => Real.sin (turn a b i)) := by
  simpa only [encode_sin] using component (b,true,i)

end RealExpr

namespace ComplexExpr
variable {f g : Angles p → ℂ}

/-- Transport a representation across an identity of functions. -/
theorem congr (hf : ComplexExpr f) (he : ∀ a, f a = g a) : ComplexExpr g :=
  funext he ▸ hf

/-- A real expression has a zero imaginary component. -/
theorem ofReal {u : Angles p → ℝ} (h : RealExpr u) :
    ComplexExpr (fun a => (u a : ℂ)) :=
  ⟨h,by simpa using (RealExpr.rat (p := p) 0)⟩

/-- The imaginary unit has rational coordinates. -/
theorem unit : ComplexExpr (fun _ : Angles p => Complex.I) :=
  ⟨by simpa using (RealExpr.rat (p := p) 0),by simpa using (RealExpr.rat (p := p) 1)⟩

/-- Add two complex expressions. -/
theorem add (hf : ComplexExpr f) (hg : ComplexExpr g) :
    ComplexExpr (fun a => f a + g a) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

/-- Complex multiplication requires only real additions, products
and subtraction in this representation. -/
theorem mul (hf : ComplexExpr f) (hg : ComplexExpr g) :
    ComplexExpr (fun a => f a * g a) := by
  simp only [ComplexExpr,Complex.mul_re,Complex.mul_im]
  exact ⟨(hf.1.mul hg.1).sub (hf.2.mul hg.2),(hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

end ComplexExpr

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
