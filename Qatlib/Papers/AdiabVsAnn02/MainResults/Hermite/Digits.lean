/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer inputs and exact coefficient tests for comparison sheets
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



/-- Integer representation of a comparison sheet at a fixed common denominator. -/
structure Digits where
  /-- Positive spatial width numerator. -/
  width : ℤ
  /-- Harmonic frequency numerator. -/
  rate : ℤ
  /-- Constant diagonal numerator. -/
  initial : ℤ
  /-- Weight numerator of the quartic square. -/
  quartic : ℤ
  /-- Center numerator of the quartic square. -/
  shift : ℤ

/-- The exact real sheet represented by these integer data. -/
def Digits.sheet (P : Digits) :=
  model (real P.width) (real P.rate) (real P.initial) (real P.quartic) (real P.shift)

/-- Conditions for a valid comparison. -/
def Digits.positive (P : Digits) : Prop := 0 < P.width ∧ 0 ≤ P.rate ∧ 0 ≤ P.quartic

/-- Scaled constant remainder, with a signed one-unit allowance. -/
def Digits.constant (P : Digits) (e : ℤ) :=
  2*(P.initial+e)*den^2+2*P.quartic*P.shift^2+1206821791035^2*den

/-- Scaled quadratic remainder for integer position a, kinetic endpoint t
and signed rounding allowance e. -/
def Digits.correction (P : Digits) (a t e : ℤ) :=
  2*P.width^4*(den^2-4*P.quartic*P.shift-2*a*den+2*e*den)+t*den^5

/-- The five signed comparisons sufficient for a lower model. -/
def Digits.lower (P : Digits) (a : ℤ) : Prop :=
  P.positive ∧ 2*P.rate*P.width^2 ≤ 38413742150*den^2 ∧
    P.quartic ≤ 1704059714518 ∧ P.constant 1 ≤ 0 ∧ P.correction a 38413742151 1 ≤ 0

/-- The five signed comparisons sufficient for an upper model. -/
def Digits.upper (P : Digits) (a : ℤ) : Prop :=
  P.positive ∧ 38413742151*den^2 ≤ 2*P.rate*P.width^2 ∧
    1704059714519 ≤ P.quartic ∧ 0 ≤ P.constant (-1) ∧ 0 ≤ P.correction a 38413742150 (-1)

instance (P : Digits) : Decidable P.positive := by unfold Digits.positive;infer_instance
instance (P : Digits) (a : ℤ) : Decidable (P.lower a) := by unfold Digits.lower;infer_instance
instance (P : Digits) (a : ℤ) : Decidable (P.upper a) := by unfold Digits.upper;infer_instance

variable {P : Digits}

/-- The integer comparisons imply all sign conditions needed for discarding rows. -/
theorem Digits.valid (hp : P.positive) : P.sheet.Valid := by
  have hd := den_pos
  exact ⟨div_pos (by exact_mod_cast hp.1) hd,
    div_nonneg (by exact_mod_cast hp.2.1) hd.le,
    (by norm_num [sheet,model]),div_nonneg (by exact_mod_cast hp.2.2) hd.le⟩

/-- Exact numerator identity for the constant coefficient. -/
theorem Digits.constant_eq (P : Digits) (e : ℤ) :
    ((P.constant e:ℤ):ℝ) = 2*(den:ℝ)^3*
      (real P.initial+real P.quartic*real P.shift^2+tilt^2/2+real e) := by
  have hd := den_pos
  unfold constant tilt real
  push_cast
  field_simp
  ring

/-- Exact numerator identity for the quadratic coefficient. -/
theorem Digits.correction_eq (hp : P.positive) (a t e : ℤ) :
    ((P.correction a t e:ℤ):ℝ) = 4*(P.width:ℝ)^4*(den:ℝ)^2*
      (1/2-2*real P.quartic*real P.shift-real a+real e+real t/(4*real P.width^4)) := by
  have hd := den_pos
  have hw : 0 < (P.width:ℝ) := by exact_mod_cast hp.1
  unfold correction real
  push_cast
  field_simp
  ring

end NumberData

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
