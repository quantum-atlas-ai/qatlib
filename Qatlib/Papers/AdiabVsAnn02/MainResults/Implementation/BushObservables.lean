/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushExtension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Whole-spin growth estimates for all correction observables

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- The finite diagonal discrepancy is polynomially bounded after
multiplication by the full auxiliary length. -/
theorem error_growth :
    Growth (fun n j => Hermite.error (long n) j*N (long n)) := by
  refine ⟨4,160256,by norm_num,Eventually.of_forall fun n i hi => ?_⟩
  have hn := long_pos n
  have hp := mul_nonneg (error_nonneg hn hi) (size_pos (long n)).le
  exact (abs_of_nonneg hp).trans_le (spin_error_weight hn hi)

/-- Polynomial growth of the complete finite error. -/
theorem finite_growth : Growth (fun n j => Hermite.error (long n) j) := by
  have h := error_growth.mul (long_rate.lower (Nat.zero_le _)).grow
  have he (n i : ℕ) : Hermite.error (long n) i*N (long n)*(1/N (long n)) =
      Hermite.error (long n) i := by
    rw [mul_assoc,mul_one_div,div_self (size_pos _).ne',mul_one]
  simpa only [he] using h

/-- The tilted quartic is polynomially bounded on all the auxiliary sites. -/
theorem quartic_growth (h : Rate 0 X) :
    Growth (fun n j => Hermite.quartic (X n) (coord n j)) :=
  (((constant_growth fourthPower).mul (coord_growth.pow 4)).add
    (h.grow.mul (coord_growth.pow 2))).sub ((constant_growth Hermite.bias).mul coord_growth)

/-- Polynomial growth of the complete finite auxiliary diagonal. -/
theorem diagonal_growth (h : Rate 0 X) :
    Growth (fun n j => diagonal (long n) (X n) j) :=
  (quartic_growth h).add ((constant_growth (Hermite.slope width)).mul finite_growth)

/-- The fifth power presents no integrability problem on the controlled families. -/
theorem adjust_growth (h : Rate 0 X) :
    Growth (fun n j => adjust (X n) (coord n j)) := by
  have ht := h.grow
  exact ((((constant_growth fifthTerm).mul (coord_growth.pow 5)).add
    (((constant_growth thirdTerm).mul ht).mul (coord_growth.pow 3))).add
    ((constant_growth secondTerm).mul (coord_growth.pow 2))).add
      (((constant_growth linearTerm).mul (ht.pow 2)).mul coord_growth)

/-- Diagonal on the longer spin including the common reference and the first correction. -/
def fullWeight (S : ℕ → ℝ) (n i : ℕ) :=
  diagonal (long n) (parameter S n) i+referenceLevel S reserveAt n+
    core n*adjust (detune S n) (coord n i)

/-- Relative edge factor after the first variation of the kinetic coefficient. -/
def fullFactor (n i : ℕ) := 1+core n*kineticSlope*coord n i

/-- Total growth bound for the site coefficient. -/
theorem full_growth (h : NearTime S) : Growth (fullWeight S) :=
  ((diagonal_growth h.parameter).add (h.reference reserveAt).grow).add
    ((core_rate.lower (Nat.zero_le _)).grow.mul (adjust_growth h.bounded))

/-- Total growth bound for the edge correction. -/
theorem factor_growth : Growth fullFactor :=
  (constant_growth 1).add (((core_rate.lower (Nat.zero_le _)).grow.mul
    (constant_growth kineticSlope)).mul coord_growth)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
