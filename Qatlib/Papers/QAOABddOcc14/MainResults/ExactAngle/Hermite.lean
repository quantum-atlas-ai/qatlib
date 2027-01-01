/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Polynomial.SumIteratedDerivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# An effective integer comparison at the fixed complex phases

The Hermite polynomial and the sum of its derivatives give a simultaneous
integer approximation. This part bounds the analytic error by a constant
to the power p. The next steps retain the actual integer approximant so
that its bit cost can be bounded.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite

open Polynomial Complex Set

/-- Polynomial for simultaneous comparison at zero and the roots of f. -/
def aux (f : ℤ[X]) (p : ℕ) : ℤ[X] := X ^ (p - 1) * f ^ p

/-- The integer polynomial used at all frequencies in a sign test. -/
def total (f : ℤ[X]) (p : ℕ) := sumIDeriv (aux f p)

private theorem derivative_path (q : ℂ[X]) (s : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => exp (s - t • s) * (sumIDeriv q).eval (t • s))
      (-s * exp (s - x • s) * q.eval (x • s)) x := by
  have h := (hasDerivAt_id' x).smul_const s
  have e := (h.const_sub s).cexp
  have v := ((sumIDeriv q).hasDerivAt (x • s)).comp x h
  convert! e.mul v using 1
  nth_rw 1 [sumIDeriv_eq_self_add q]
  simp only [one_smul, eval_add, Function.comp_apply]
  ring

private theorem path_bound (q : ℂ[X]) (s : ℂ) (B : ℝ)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ‖-s * exp (s - x • s) * q.eval (x • s)‖ ≤ B) :
    ‖exp s * (sumIDeriv q).eval 0 - (sumIDeriv q).eval s‖ ≤ B := by
  have e := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => exp (s - t • s) * (sumIDeriv q).eval (t • s))
    (f' := fun t : ℝ => -s * exp (s - t • s) * q.eval (t • s))
    (fun x _ => (derivative_path q s x).hasDerivWithinAt)
    (fun x hx => h x ⟨hx.1,hx.2.le⟩)
  rw [norm_sub_rev]
  simpa using e

/-- For fixed f and s a single constant bounds the analytic error for
every p. The derivative sum is explicit, including its value at zero. -/
theorem exponential_bound (f : ℤ[X]) (s : ℂ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p : ℕ, 0 < p →
      ‖exp s * (↑((total f p).eval 0) : ℂ) - aeval s (total f p)‖ ≤ B ^ p := by
  let H (x : ℝ) :=
    max ‖-s * exp (s - x • s)‖ 1 * max ‖x • s‖ 1 * max ‖aeval (x • s) f‖ 1
  have hc : Continuous H := by
    unfold H
    fun_prop
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)) hc.continuousOn
  refine ⟨max (H x) 1, le_max_right _ _, fun p hp => ?_⟩
  have eq : (↑((total f p).eval 0) : ℂ) =
      (sumIDeriv ((aux f p).map (algebraMap ℤ ℂ))).eval 0 := by
    rw [sumIDeriv_map, total, eval_zero_map]
    rfl
  rw [eq, total, aeval_sumIDeriv_eq_eval]
  apply path_bound
  intro t ht
  have he : 0 ≤ H t := by unfold H; positivity
  refine le_trans ?_ (pow_le_pow_left₀ he ((hx ht).trans (le_max_left _ _)) p)
  unfold H
  rw [aux, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_pow,
    eval_mul, eval_pow, eval_X, eval_pow, eval_map_algebraMap, norm_mul,
    norm_mul ((t • s) ^ (p - 1)), Complex.norm_pow, Complex.norm_pow, ← mul_assoc, mul_pow, mul_pow]
  refine mul_le_mul (mul_le_mul ?_ ?_ (by positivity) (by positivity)) ?_
    (by positivity) (by positivity)
  · exact (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) hp.ne')
  · exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le _ _))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite
