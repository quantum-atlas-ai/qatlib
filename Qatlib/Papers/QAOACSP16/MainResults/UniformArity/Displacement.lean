/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.IntegerSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reducing the true sign score to two exponential moments

Away from one open interval only a trivial bound is used. Inside
it, the comparison sign gives the same pointwise score. Its signed
expectation is zero without any conditioning on the interval.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.IntegralJump

open Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- Pointwise score comparison, also valid at both boundary ties. -/
theorem outside {x y u d N : ℝ} {z : ℤ} (hn : 0 < N) (hu : |u| ≤ d/2)
    (h : 2*x = z+y/N) (b : Bool) :
    u * Smooth.sign b x - u * side z ≤ d * (Real.exp (y/64) +
      Real.exp (-N/64)*Real.exp (-y/64)) := by
  have hd : 0 ≤ d := by linarith only [hu,abs_nonneg u]
  have hs : |side z| = 1 := by unfold side;split <;> norm_num
  have hb : u * Smooth.sign b x - u * side z ≤ d := by
    have h₁ := le_abs_self (u * Smooth.sign b x)
    have h₂ := neg_le_abs (u * side z)
    rw [abs_mul,Smooth.abs_sign,mul_one] at h₁
    rw [abs_mul,hs,mul_one] at h₂
    linarith only [h₁,h₂,hu]
  by_cases hr : 0 ≤ y
  · exact hb.trans (le_mul_of_one_le_right hd
      ((Real.one_le_exp_iff.mpr (by positivity)).trans (le_add_of_nonneg_right (by positivity))))
  by_cases hl : -N < y
  · rw [agree h (by rw [lt_div_iff₀ hn];linarith) (div_neg_of_neg_of_pos (lt_of_not_ge hr) hn) b,
      sub_self]
    positivity
  refine hb.trans (le_mul_of_one_le_right hd (le_add_of_nonneg_of_le (by positivity) ?_))
  rw [← Real.exp_add,Real.one_le_exp_iff]
  linarith

variable {P : Type} [Fintype P] [DecidableEq P] {m : ℕ}
variable (p : Fin m → FinDist P) (u z r : Fin m → P → ℝ)
variable (J : Fin m → P → ℤ) (S : Finset (Fin m))

/-- The displacement controls the actual gain, with a common multiplier
d that can be any bound on the number of active labels. -/
theorem compare {d N : ℝ} (hn : 0 < N) (hd : (S.card:ℝ) ≤ d)
    (hc : ∀ i, (p i).expect (u i) = 0) (hb : ∀ i ∈ S, ∀ t, |u i t| ≤ 1/2)
    (hs : ∀ i ∈ S, ∀ t, u i t = 0 ∨ J i t = 0)
    (he : ∀ i ∈ S, ∀ t, 2*z i t = (J i t : ℝ) + r i t / N) (b : Bool) :
    Smooth.score p u z S (Smooth.sign b) ≤ d *
      ((independentSampleLaw p).expect (fun ω => Real.exp (subtotal r S ω/64)) +
       Real.exp (-N/64) * (independentSampleLaw p).expect
        (fun ω => Real.exp (-subtotal r S ω/64))) := by
  have hu (ω : Fin m → P) : |subtotal u S ω| ≤ d/2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i hi => hb i hi (ω i)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    linarith
  have hh (ω : Fin m → P) :
      2*subtotal z S ω = (total J S ω : ℝ) + subtotal r S ω / N := by
    rw [subtotal,total,subtotal,Int.cast_sum,Finset.mul_sum,Finset.sum_div,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => he i hi _
  have h := Avg.mono (independentSampleLaw p) fun ω => outside hn (hu ω) (hh ω) b
  rw [Avg.sub,cancellation J S p u hc hs,sub_zero,Avg.mul,Avg.add,Avg.mul] at h
  exact h

end Qatlib.Papers.QAOACSP16.MainResults.IntegralJump
