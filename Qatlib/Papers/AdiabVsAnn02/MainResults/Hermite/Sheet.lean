/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Form
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One-sided models with freely chosen rationalizable coefficients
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

/-- An occupation spectrum plus a polynomial in the coordinate, with two
squared residuals whose omitted rows can be discarded in a lower bound. -/
structure Sheet where
  /-- Spatial width of the spin. -/
  width : ℝ
  /-- Harmonic energy unit. -/
  unit : ℝ
  /-- Constant part of the diagonal. -/
  floor : ℝ
  /-- Coefficient of the fourth-degree square. -/
  fourth : ℝ
  /-- Center of the square in the squared coordinate. -/
  shift : ℝ
  /-- Coefficient of the second-degree square. -/
  second : ℝ
  /-- Center of the square in the coordinate. -/
  center : ℝ

namespace Sheet

/-- Diagonal ladder of a comparison sheet. -/
def diag (A : Sheet) (i : ℕ) := A.unit*(2*i+1)+A.floor

/-- Coordinate polynomial after subtracting the harmonic term. -/
def polynomial (A : Sheet) (x : ℝ) :=
  A.floor+A.second*(x-A.center)^2+A.fourth*(x^2-A.shift)^2

/-- Finite linear residual at row i. -/
def line (A : Sheet) (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  op n A.width f i-A.center*f i

/-- Finite quadratic residual at row i. -/
def square (A : Sheet) (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  op n A.width (op n A.width f) i-A.shift*f i

/-- Exact finite comparison form in the occupation coordinates. -/
def form (A : Sheet) (n : ℕ) (f : ℕ → ℝ) :=
  weighted n A.diag f+A.second*mass₁ n (A.line n f)+A.fourth*mass₁ n (A.square n f)

/-- One-sided conditions for a lower sheet. -/
def Below (A : Sheet) (a : ℝ) : Prop :=
  A.unit ≤ slope A.width ∧ ∀ x, A.polynomial x ≤ residual A.width a x

/-- One-sided conditions for an upper sheet. -/
def Above (A : Sheet) (a : ℝ) : Prop :=
  slope A.width ≤ A.unit ∧ ∀ x, residual A.width a x ≤ A.polynomial x

/-- A comparison sheet acts exactly as the specified polynomial in
the position basis plus the harmonic ladder. -/
theorem mixed (A : Sheet) (h : Dual n f g) :
    A.form n f = weighted n (fun i => A.unit*(2*i+1)) f+
      weighted n (fun i => A.polynomial (location n A.width i)) g := by
  have hl : mass₁ n (A.line n f) =
      weighted n (fun i => (location n A.width i-A.center)^2) g := by
    have ht := (h.subtract (h.position A.width) A.center).mass
    rw [← show _ = mass₁ n (A.line n f) from ht,mass₁,weighted]
    refine sum_congr rfl fun i _ => ?_
    rw [multiply,← mul_pow,sub_mul]
  have hq : mass₁ n (A.square n f) =
      weighted n (fun i => (location n A.width i^2-A.shift)^2) g := by
    have ht := (h.subtract ((h.position A.width).position A.width) A.shift).mass
    rw [← show _ = mass₁ n (A.square n f) from ht,mass₁,weighted]
    refine sum_congr rfl fun i _ => ?_
    rw [multiply,multiply]
    ring
  have hd : weighted n A.diag f =
      weighted n (fun i => A.unit*(2*i+1)) f+A.floor*mass₁ n g := by
    rw [h.mass]
    simp only [weighted,diag,add_mul,mass₁,sum_add_distrib,mul_sum]
  rw [form,hd,hl,hq]
  simp only [weighted,mass₁,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [polynomial]
  ring

end Sheet

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
