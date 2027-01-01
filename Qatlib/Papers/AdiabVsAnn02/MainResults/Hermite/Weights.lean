/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Coordinates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The common integer scale for the entire variational excess
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}
variable {A B : Sheet}
variable {H : (ℕ → ℝ) → ℝ}

namespace NumberData

variable {P Q : Digits} {A₀ B₀ E₀ : ℤ}

/-- Numerator of the shifted harmonic ladder at row j. -/
def Digits.rateAt (P : Digits) (E : ℤ) (j : ℕ) :=
  P.rate*(2*j+1)+P.initial-E

/-- Diagonal coefficient at the common fifth-power integer scale. -/
def Digits.main (P : Digits) (E : ℤ) (j : ℕ) :=
  (j.factorial:ℤ)*P.rateAt E j*den^4

/-- Weight of the integer linear residual square. -/
def leftScale (j : ℕ) := (j.factorial:ℤ)*500000000000*den^2

/-- Weight of the integer quadratic residual square. -/
def Digits.rightScale (P : Digits) (j : ℕ) := (j.factorial:ℤ)*P.quartic

/-- The integer rate test controls every omitted diagonal entry. -/
theorem Digits.tail (h : 0 ≤ P.rateAt E₀ i) : real E₀ ≤ P.sheet.diag i := by
  have hd := den_pos
  simp only [Sheet.diag,sheet,model,real]
  have hv : (0:ℝ) ≤ (P.rateAt E₀ i:ℝ) := by exact_mod_cast h
  rw [rateAt] at hv
  push_cast at hv
  field_simp
  linarith only [hv]

/-- Diagonal polynomial identity under the factorial change of variables. -/
theorem Digits.main_eq (P : Digits) (E : ℤ) (f : ℕ → ℝ) (j : ℕ) :
    (den:ℝ)^5*(P.sheet.diag j*amplitude f j^2-real E*amplitude f j^2) =
      (P.main E j:ℝ)*f (j+2)^2 := by
  have hd := den_pos
  rw [amplitude,mul_pow,sq_sqrt (fac_pos _).le]
  simp only [Sheet.diag,sheet,model,real,Digits.main,rateAt,fac]
  push_cast
  field_simp

/-- The linear square has the fixed coefficient one half. -/
theorem Digits.left_eq (P : Digits) (h : Padded f) (j : ℕ) :
    (den:ℝ)^5*(P.sheet.second*P.sheet.firstRow (amplitude f) j^2) =
      (leftScale j:ℝ)*P.left j f^2 := by
  have he := congrArg (· ^ 2) (P.line h j)
  simp only [mul_pow,neg_sq,sq_sqrt (fac_pos j).le] at he
  have hu : (leftScale j:ℝ) = (den:ℝ)^3/2*fac j := by
    rw [leftScale,fac]
    push_cast
    norm_num [den]
    ring
  rw [hu,show P.sheet.second = 1/2 from rfl]
  linarith only [congrArg (fun x => (den:ℝ)^3*x/2) he]

/-- Quadratic square at the common integer scale. -/
theorem Digits.right_eq (P : Digits) (h : Padded f) (j : ℕ) :
    (den:ℝ)^5*(P.sheet.fourth*P.sheet.secondRow (amplitude f) j^2) =
      (P.rightScale j:ℝ)*P.right j f^2 := by
  have he := congrArg (· ^ 2) (P.quad h j)
  simp only [mul_pow,sq_sqrt (fac_pos j).le] at he
  have hd := den_pos
  have hu : (P.rightScale j:ℝ) = (P.quartic:ℝ)*fac j := by
    rw [rightScale,fac,Int.cast_mul,mul_comm]
    norm_cast
  rw [hu,show P.sheet.fourth = (P.quartic:ℝ)/den from rfl]
  calc
    _ = (P.quartic:ℝ)*(((den:ℝ)^2)^2*P.sheet.secondRow (amplitude f) j^2) := by
      field_simp
    _ = _ := by rw [he];ring

end NumberData

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
