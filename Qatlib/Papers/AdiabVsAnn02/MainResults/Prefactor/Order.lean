/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Lower
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An O(log n) remainder in the logarithm of the true path minimum
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

/-- For each fixed penalty, the logarithmic error in approximating
the minimum gap by the action exponential is at most a constant times
log n. The constant does not depend on the lattice size. -/
theorem logarithmic (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |log (symGap q n)+n*instantonAction q t θ φ| ≤ C*log n := by
  obtain ⟨L,hr⟩ := regularity hw hq (admissible hw)
  obtain ⟨H,hh⟩ := suitable q hw.1.2 (weight θ) (weight φ) (admissible hw).1 L
  refine ⟨16*H+10,by linarith only [hh.1],?_⟩
  filter_upwards [lower_minimum hw hq hr hh,upper_minimum hw hq hr hh,eventually_ge_atTop 1]
    with n hl hu hn
  have h₁ := log_le_log (exp_pos _) hl
  have h₂ := log_le_log ((exp_pos _).trans_le hl) hu
  rw [log_exp] at h₁ h₂
  have hn' := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hn',mul_le_mul_of_nonneg_right hh.1 hn']

/-- Turn a logarithmic bound into an ordinary polynomial estimate
with an integral exponent. -/
theorem power_pair (hn : 1 ≤ n) (hu : 0 < u) {C : ℝ} {k : ℕ} (hk : C ≤ k)
    (he : |log u+n*r| ≤ C*log n) :
    exp (-(n*r))/(n:ℝ)^k ≤ u ∧ u ≤ (n:ℝ)^k*exp (-(n*r)) := by
  have hp : 0 < (n:ℝ) := by positivity
  have h₁ := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  obtain ⟨ha,hb⟩ := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right hk h₁))
  have hh : 0 < (n:ℝ)^k := pow_pos hp k
  rw [div_le_iff₀ hh]
  constructor
  · apply (log_le_log_iff (exp_pos _) (mul_pos hu hh)).mp
    rw [log_exp,log_mul hu.ne' hh.ne',log_pow]
    linarith only [ha]
  apply (log_le_log_iff hu (mul_pos hh (exp_pos _))).mp
  rw [log_mul hh.ne' (exp_pos _).ne',log_pow,log_exp]
  linarith only [hb]

/-- The physical minimum is between the reciprocal polynomial and
polynomial multiples of the *same* action exponential. -/
theorem symmetric_order (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      exp (-(n*instantonAction q t θ φ))/(n:ℝ)^k ≤ symGap q n ∧
      symGap q n ≤ (n:ℝ)^k*exp (-(n*instantonAction q t θ φ)) := by
  obtain ⟨C,_,hc⟩ := logarithmic hw hq
  obtain ⟨k,hk⟩ := exists_nat_gt C
  refine ⟨k,?_⟩
  filter_upwards [hc,eventually_ge_atTop 3] with n he hn
  exact power_pair (by omega : 1 ≤ n) (symmetric_positive hq hn) hk.le he

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
