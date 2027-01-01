/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Factorial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact boundary rows for the integer occupation coordinates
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

/-- Fixed integer numerator of the comparison tilt. -/
def tiltNum : ℤ := 1206821791035

/-- Numerator of one application of the centered coordinate. -/
def Digits.left (P : Digits) (j : ℕ) (f : ℕ → ℝ) :=
  (P.width:ℝ)*f (j+1)+tiltNum*f (j+2)+(P.width:ℝ)*(j+1)*f (j+3)

/-- Numerator of two applications of the coordinate followed by the constant shift. -/
def Digits.right (P : Digits) (j : ℕ) (f : ℕ → ℝ) :=
  (P.width:ℝ)^2*f j+((P.width:ℝ)^2*(2*j+1)-(P.shift:ℝ)*den)*f (j+2)+
    (P.width:ℝ)^2*(j+1)*(j+2)*f (j+4)

/-- After one ladder step the entry corresponding to missing occupation
minus one is still zero. -/
theorem Padded.jump (h : Padded f) (σ : ℝ) : NumberData.jump σ f 1 = 0 := by
  simp [NumberData.jump,h.1]

/-- A second ladder step is exact even at the two rows adjacent to the
zeroth mode. -/
theorem Padded.repeat (h : Padded f) (σ : ℝ) (i : ℕ) :
    ladder σ (ladder σ (amplitude f)) i =
      √(fac i)*(σ^2*(f i+(2*i+1)*f (i+2)+(i+1:ℝ)*(i+2)*f (i+4))) := by
  rw [ladder_plain h.2,ladder_plain (h.jump σ),amplitude]
  simp only [NumberData.jump,show i+2-1 = i+1 by omega,show i+1-1 = i by omega,
    show i+2+1-1 = i+2 by omega,Nat.cast_add,Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Exact linear comparison row, with the sign from increasing Hamming weight. -/
theorem Digits.line (P : Digits) (h : Padded f) (i : ℕ) :
    (den:ℝ)*P.sheet.firstRow (amplitude f) i = -√(fac i)*P.left i f := by
  have hd := den_pos
  rw [Sheet.firstRow,ladder_plain h.2,amplitude,jump,amplitude,
    show i+2-1 = i+1 by omega,Nat.cast_add,Nat.cast_one]
  simp only [Digits.sheet,model,tilt,real,Digits.left,tiltNum]
  push_cast
  field_simp
  ring

/-- Exact quadratic comparison row in the same coordinate convention. -/
theorem Digits.quad (P : Digits) (h : Padded f) (i : ℕ) :
    (den:ℝ)^2*P.sheet.secondRow (amplitude f) i = √(fac i)*P.right i f := by
  have hd := den_pos
  rw [Sheet.secondRow,h.repeat,amplitude]
  simp only [Digits.sheet,model,real,Digits.right]
  field_simp
  ring

end NumberData

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
