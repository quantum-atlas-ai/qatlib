/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Comparator
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removing square roots from the harmonic recurrence by factorial weights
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

/-- Input convention with two initial zeros, including the absent negative indices. -/
def Padded (f : ℕ → ℝ) : Prop := f 0 = 0 ∧ f 1 = 0

/-- The factorial weight in occupation coordinate j. -/
def fac (j : ℕ) : ℝ := j.factorial

/-- Embed padded coefficients in the normalized occupation basis. -/
def amplitude (f : ℕ → ℝ) (j : ℕ) := √(fac j)*f (j+2)

/-- Inverse factorial coordinates, extending by zero at the two absent indices. -/
def encode (f : ℕ → ℝ) (j : ℕ) := if j < 2 then 0 else f (j-2)/√(fac (j-2))

/-- The factorial change of coordinates is nonsingular. -/
theorem fac_pos (j : ℕ) : 0 < fac j := by
  unfold fac
  exact_mod_cast Nat.factorial_pos j

/-- Successive factorial weights. -/
theorem fac_succ (j : ℕ) : fac (j+1) = ((j:ℝ)+1)*fac j := by
  rw [fac,fac,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]

/-- Every encoded vector has the required two leading zeros. -/
theorem padded_encode (f : ℕ → ℝ) : Padded (encode f) := by simp [Padded,encode]

/-- Exact inverse in the occupation basis. -/
theorem amplitude_encode (f : ℕ → ℝ) : amplitude (encode f) = f := by
  funext j
  rw [amplitude,encode,ite_eq_right (by omega),Nat.add_sub_cancel,
    mul_div_cancel₀ _ (sqrt_pos.mpr (fac_pos j)).ne']

/-- Exact inverse on padded coefficients. -/
theorem Padded.encode_amplitude (h : Padded f) : encode (amplitude f) = f := by
  funext j
  rw [encode]
  split
  · rename_i hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact h.1.symm
    exact h.2.symm
  rename_i hj
  rw [amplitude,mul_div_cancel_left₀ _ (sqrt_pos.mpr (fac_pos _)).ne',
    Nat.sub_add_cancel (by omega)]

/-- Linear combination of occupation coefficients in the same factorial convention. -/
theorem amplitude_linear (x y : ℝ) (f g : ℕ → ℝ) :
    amplitude (x • f+y • g) = x • amplitude f+y • amplitude g := by
  funext j
  simp only [amplitude,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

/-- Recurrence on padded coefficients with integer row weights. -/
def jump (σ : ℝ) (f : ℕ → ℝ) (j : ℕ) :=
  -σ*(f (j-1)+(↑(j-1):ℝ)*f (j+1))

private theorem down (hf : f 1 = 0) (i : ℕ) :
    √(i:ℝ)*amplitude f (i-1) = √(fac i)*f (i+1) := by
  cases i with
  | zero => simp [hf]
  | succ i =>
    rw [amplitude,Nat.add_sub_cancel,fac_succ,sqrt_mul (by positivity),Nat.cast_succ,mul_assoc]

/-- One ladder application is a nearest-neighbor recurrence with no radicals
in the factorial coordinates. -/
theorem ladder_plain (hf : f 1 = 0) (σ : ℝ) :
    ladder σ (amplitude f) = amplitude (jump σ f) := by
  funext i
  rw [ladder,down hf,amplitude,amplitude,fac_succ,sqrt_mul (by positivity),
    jump,show i+2-1 = i+1 by omega,Nat.cast_add,Nat.cast_one]
  have hh := sq_sqrt (by positivity : 0 ≤ (i:ℝ)+1)
  linear_combination -σ * √(fac i) * f (i+3) * hh

end NumberData

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
