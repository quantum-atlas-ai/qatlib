/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Infinite
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Moment matrices for the limiting QAOA messages

The sign of a product is independent of the chosen encoding of the
two spin labels. Expanding the squared interaction gives Eq. (4.26)
and identifies the existing G iteration with the moments in Eq. (4.28).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


/-- Two spins encoded as a complex number of modulus one. -/
def zz (x y : Bool) : ℂ := sgn x y

theorem zz_cross (x y z w : Bool) : zz x y * zz z w = zz x z * zz y w := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp [zz,sgn]

/-- Intersection of two spin coordinates in a weighted path sum. -/
def moment (w : Bits p → ℂ) (j k : Pos p) := ∑ a, w a * zz (a j) (a k)

/-- The quadratic form of the previous moment matrix. -/
def energy (γ : Fin p → ℝ) (M : Pos p → Pos p → ℂ) (a : Bits p) :=
  ∑ j, ∑ k, M j k * (Gamma γ j : ℂ) * (Gamma γ k : ℂ) * zz (a j) (a k)

theorem dot_complex (γ : Fin p → ℝ) (a b : Bits p) :
    (dot (Gamma γ) a b : ℂ) = ∑ i, (Gamma γ i : ℂ) * zz (a i) (b i) := by
  simp only [dot,zz,Complex.ofReal_sum,Complex.ofReal_mul]

/-- Expansion of the second moment of the signed interaction. -/
theorem square (γ : Fin p → ℝ) (w : Bits p → ℂ) (a : Bits p) :
    ∑ b, w b * (dot (Gamma γ) a b : ℂ)^2 = energy γ (moment w) a := by
  simp only [dot_complex,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [moment,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := zz_cross (a j) (b j) (a k) (b k)
  calc
    _ = (w b * (Gamma γ j : ℂ) * (Gamma γ k : ℂ)) *
        (zz (a j) (b j) * zz (a k) (b k)) := by ring
    _ = _ := by rw [h];ring

variable (β γ : Fin p → ℝ)

/-- The moment formula, valid also beyond the prescribed depth p. -/
theorem G_moment (m : ℕ) : G β γ m = moment (weight β γ m) := by
  induction m with
  | zero =>
    funext j k
    simp only [weight,H,mul_one,moment]
    rfl
  | succ m ih =>
    funext j k
    change ∑ a, f β a * zz (a j) (a k) *
      Complex.exp (-(1/2:ℂ) * energy γ (G β γ m) a) = _
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih,← square]
    simp only [weight,H]
    ring

/-- Eq. (4.26) in the original matrix coordinates. -/
theorem H_matrix (m : ℕ) (a : Bits p) :
    H β γ (m+1) a = Complex.exp (-(1/2:ℂ) * energy γ (G β γ m) a) := by
  rw [H,G_moment,← square]
  rfl

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
