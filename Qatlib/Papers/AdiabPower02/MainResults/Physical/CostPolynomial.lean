/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CostScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One polynomial in nT and the classical evaluation budget

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

namespace Cost

open Real
variable {w : Fin b → ℝ} {p : Network n m b} {f h : Reg n → ℝ} {c d L : ℕ}

variable {B R X J K : ℝ}

/-- Upper bound for the step count as a function of X = nT. -/
def gridPolynomial (J K ε X : ℝ) (k : ℕ) :=
  (J+K+J*K)*X^(k+2)/(ε/2)+1

/-- Both cost widths and both NAND counts are bounded by B.
Every operation in this expression is polynomial in X, R and B at fixed ε. -/
def operations (ε X R B : ℝ) :=
  R*(2*X + 4*B + 18*B*(16*π*B*R/ε+2)^2)

/-- The sharper step estimate implies the displayed polynomial bound. -/
theorem steps_le (k : ℕ) (hn : 1 ≤ (n:ℝ)) (ht : 1 ≤ T)
    (hj : 0 ≤ J) (hk : 0 ≤ K) (he : 0 < ε) :
    steps J K T ε n k ≤ gridPolynomial J K ε (n*T) k := by
  have h0 : 0 ≤ T := by linarith
  have h1 := pow_le_pow_right₀ ht (by omega : 2 ≤ k+2)
  have h2 := pow_le_pow_right₀ hn (by omega : k+1 ≤ k+2)
  unfold steps gridPolynomial
  rw [mul_pow,mul_comm (T^2),mul_assoc (J+K+J*K),mul_comm (T^2)]
  gcongr

/-- Size of one phase with NAND and wire counts bounded separately. -/
theorem price_le (he : 0 < ε) (hb : (b:ℝ) ≤ B) (hc : (c:ℝ) ≤ B)
    (hr : (r:ℝ) ≤ R) :
    (price b c r ε:ℝ) ≤ 2*B+B*(9*(16*π*B*R/ε+2)^2) := by
  have hB := (Nat.cast_nonneg _).trans hb
  have hR := (Nat.cast_nonneg _).trans hr
  have hv : (resolution b r ε:ℝ) ≤ 16*π*B*R/ε+2 := by
    rw [resolution,Nat.cast_succ]
    have hu : 16*π*b*r/ε ≤ 16*π*B*R/ε := by gcongr
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*π*b*r/ε)]
  unfold price
  push_cast
  gcongr

/-- Total count of physical elementary gates. -/
theorem total (p : Network n m b) (q : Network n m d) (he : 0 < ε)
    (hn : (n:ℝ) ≤ X) (hr : (r:ℝ) ≤ R) (hb : (b:ℝ) ≤ B) (hd : (d:ℝ) ≤ B)
    (hp : (p.program.length:ℝ) ≤ B) (hq : (q.program.length:ℝ) ≤ B) :
    ((r * perStep p q r ε : ℕ):ℝ) ≤ operations ε X R B := by
  have hR := (Nat.cast_nonneg _).trans hr
  rw [Nat.cast_mul,operations]
  refine (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hR
  unfold perStep
  push_cast
  linarith [price_le he hb hp hr,price_le he hd hq hr]

end Cost

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
