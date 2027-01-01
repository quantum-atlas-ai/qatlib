/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Number
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Completing two positive squares before truncating the spin
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}

open Matrix
open StrongField (clip)
variable {f₁ g₁ f₂ g₂ : ℕ → ℝ}

/-- Center in the squared-coordinate residual, for a free positive parameter b. -/
def qCenter (σ a b : ℝ) := (b-a+slope σ/(2*σ^2))/(2*fourthPower)

/-- Center in the coordinate residual. -/
def lCenter (b : ℝ) := bias/(2*b)

/-- Scalar left after completing both squares. -/
def base (σ a b : ℝ) := -(fourthPower*qCenter σ a b^2+b*lCenter b^2)

/-- The exact diagonal term after completing the two residual squares. -/
def diagonal (σ a b : ℝ) (i : ℕ) := number σ i+base σ a b

/-- The remainder is a sum of a shifted quadratic and shifted quartic square. -/
theorem complete (hs : 0 < σ) (hb : 0 < b) (a x : ℝ) :
    residual σ a x = base σ a b+b*(x-lCenter b)^2+
      fourthPower*(x^2-qCenter σ a b)^2 := by
  have hq : 2*fourthPower*qCenter σ a b = b-a+slope σ/(2*σ^2) :=
    mul_div_cancel₀ _ (mul_pos zero_lt_two fourth_positive).ne'
  have hl : 2*b*lCenter b = bias := mul_div_cancel₀ _ (by positivity)
  have he : slope σ/2*(x/σ)^2 = slope σ/(2*σ^2)*x^2 := by field_simp
  rw [residual,he,quartic,base]
  linarith only [congrArg (· * x^2) hq,congrArg (· * x) hl]

/-- Difference of a spatially multiplied state and a scalar multiple
transforms exactly as the corresponding operator on coefficients. -/
theorem Dual.subtract (h : Dual n f g) (k : Dual n f₁ g₁) (r : ℝ) :
    Dual n (fun i => f₁ i-r*f i) (fun i => g₁ i-r*g i) := by
  have hh := k.combo h 1 (-r)
  simpa only [one_smul,neg_smul,← sub_eq_add_neg] using! hh

/-- The coordinate residual in occupation coordinates. -/
def linear (n : ℕ) (σ b : ℝ) (f : ℕ → ℝ) (i : ℕ) := op n σ f i-lCenter b*f i

/-- The squared-coordinate residual in occupation coordinates. -/
def quadratic (n : ℕ) (σ a b : ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  op n σ (op n σ f) i-qCenter σ a b*f i

/-- The linear residual has the exact weighted norm on the position side. -/
theorem Dual.linear_mass (h : Dual n f g) (σ b : ℝ) :
    mass₁ n (linear n σ b f) = weighted n (fun i => (location n σ i-lCenter b)^2) g := by
  have ht := (h.subtract (h.position σ) (lCenter b)).mass
  rw [← show _ = mass₁ n (linear n σ b f) from ht,mass₁,weighted]
  refine sum_congr rfl fun i _ => ?_
  rw [multiply,← mul_pow,sub_mul]

/-- The quadratic residual is evaluated without dropping either boundary row. -/
theorem Dual.quadratic_mass (h : Dual n f g) (σ a b : ℝ) :
    mass₁ n (quadratic n σ a b f) = weighted n (fun i => (location n σ i^2-qCenter σ a b)^2) g := by
  have ht := (h.subtract ((h.position σ).position σ) (qCenter σ a b)).mass
  rw [← show _ = mass₁ n (quadratic n σ a b f) from ht,mass₁,weighted]
  refine sum_congr rfl fun i _ => ?_
  rw [multiply,multiply]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
