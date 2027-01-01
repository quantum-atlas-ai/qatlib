/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Poisson
public import Qatlib.Papers.JohnsonWalk16.MainResults.CriticalRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Size of the critical window in the original rate units

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n : ℕ} {v w : JohnsonVertex n 3} {t γ E β δ ε a b : ℝ}

open CubicSpectrum

/-- Dimensionless mismatch in units of the search resonance width. -/
def detuning (n : ℕ) (γ : ℝ) :=
  |γ / refRate n - 1| * Real.sqrt (n.choose 3)

/-- Exact match between the reference energy and the diagonal term in the
paper's changed basis. -/
theorem ref_eq (n : ℕ) (γ : ℝ) : refEnergy n 3 γ = Er γ n := by
  simp only [refEnergy,valency,Er,Nat.cast_ofNat]
  ring

/-- The rate in (7) is positive in the range of the paper. -/
theorem positive_rate (hn : 6 ≤ n) : 0 < gammaC n := by
  have hp : 0 < n := by omega
  unfold gammaC
  positivity

/-- Exact relative detuning of the paper's two-term rate, including the remainder. -/
theorem mismatch (hn : 6 ≤ n) :
    gammaC n / refRate n - 1 = (14 - 29*(n:ℝ)) / (n * mass n) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc := mass_pos n
  have hN : (n.choose 3:ℝ) = (n:ℝ)*(n-1)*(n-2)/6 := by
    linarith only [three_count (n:=n) (by omega)]
  rw [gammaC,refRate,hN,div_div_eq_mul_div]
  field_simp
  unfold mass
  ring

/-- A quadratically small relative error at the printed rate. -/
theorem mismatch_bound (hn : 6 ≤ n) :
    |gammaC n / refRate n - 1| ≤ 15 / (n:ℝ)^2 := by
  have hp : (6:ℝ) ≤ n := by exact_mod_cast hn
  have ha : (0:ℝ) < n := by linarith
  have hc := mass_pos n
  rw [mismatch hn,abs_div,abs_of_pos (mul_pos ha hc),abs_of_neg (by linarith :
    14-29*(n:ℝ) < 0),div_le_div_iff₀ (by positivity) (by positivity)]
  unfold mass
  linarith only [sq_nonneg (n:ℝ),ha,pow_pos ha 3]

/-- The input overlap is at most four times the inverse three-halves power of n. -/
theorem overlap_le (hn : 6 ≤ n) : ρ (n.choose 3) ≤ 4 * ρ n / n := by
  have ha : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb := count_pos (n:=n) (by omega)
  have hx := rho_pos (m:=n) (by omega)
  have he : (ρ (n.choose 3))^2 ≤ (4 * ρ n / n)^2 := by
    rw [div_pow,mul_pow,rho_sq,rho_sq]
    field_simp
    nlinarith only [(volume hn).1,hb]
  exact le_of_sq_le_sq he (by positivity)

/-- Multiplying the detuning by the square root of the actual vertex count
still leaves a vanishing quantity. -/
theorem drift_bound (hn : 6 ≤ n) : detuning n (gammaC n) ≤ 15 * ρ n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs := rho_pos (m:=n) (by omega)
  have h₁ : Real.sqrt (n.choose 3) ≤ (n:ℝ)^2 * ρ n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,rho_sq]
    field_simp
    nlinarith only [(volume hn).2, mul_le_mul_of_nonneg_right (volume hn).2 hp.le]
  unfold detuning
  refine (mul_le_mul (mismatch_bound hn) h₁ (by positivity) (by positivity)).trans_eq ?_
  field_simp

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
