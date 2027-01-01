/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.FactorBound

/-!
# Differentiating the actual relative gain in DB-QITE

Equations (172)–(185) of arXiv:2412.04554v2 express the fidelity
update in terms of the squared modulus of the ground-state factor.
Here both factors are differentiated, including the endpoint terms
in the Leibniz rule. The relative gain is a real function of real time.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.FactorProduct

open Matrix GroundFactor
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Relative ground-fidelity gain at time t, so the step size is t². -/
def gain (lam : ι → ℝ) (ψ : ι → ℂ) (t : ℝ) : ℝ := Complex.normSq (g lam ψ t) - 1

/-- Exact relationship between the scalar and the executed ground weight. -/
theorem update {lam : ι → ℝ} {ψ : ι → ℂ} (hψ : IsState ψ) {z : ι}
    (hz : lam z = 0) (s : ℝ) :
    weight (dbqiteNext lam s ψ) z = (1 + gain lam ψ (Real.sqrt s)) * weight ψ z := by
  rw [weight, coordinate hψ hz, Complex.normSq_mul, gain]
  unfold weight
  ring

/-- One real entry in the product rule for |g|². -/
def entry (lam : ι → ℝ) (ψ : ι → ℂ) (i j : ℕ) (t : ℝ) : ℝ :=
  (iteratedDeriv i (g lam ψ) t * conj (iteratedDeriv j (g lam ψ) t)).re

variable (lam : ι → ℝ) (ψ : ι → ℂ)

/-- Interchanging the two derivative orders does not change the real part. -/
theorem symmetric (i j : ℕ) (t : ℝ) : entry lam ψ i j t = entry lam ψ j i t := by
  simp [entry,Complex.mul_re]
  ring

private theorem term_step (i j : ℕ) (t : ℝ) :
    HasDerivAt (entry lam ψ i j) (entry lam ψ (i+1) j t + entry lam ψ i (j+1) t) t := by
  have he (n : ℕ) : HasDerivAt (iteratedDeriv n (g lam ψ))
      (iteratedDeriv (n+1) (g lam ψ) t) t := by
    rw [funext (derivatives lam ψ n), derivatives]
    exact derivative lam ψ n t
  have hc : HasDerivAt (fun x => conj (iteratedDeriv j (g lam ψ) x))
      (conj (iteratedDeriv (j+1) (g lam ψ) t)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (he j)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((he i).mul hc)

/-- Product-rule terms before collecting equal contributions. -/
def terms : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, i, j, t => entry lam ψ i j t
  | n+1, i, j, t => terms n (i+1) j t + terms n i (j+1) t

private theorem next (n i j : ℕ) (t : ℝ) :
    HasDerivAt (terms lam ψ n i j) (terms lam ψ (n+1) i j t) t := by
  induction n generalizing i j with
  | zero => exact term_step lam ψ i j t
  | succ n ih => exact (ih (i+1) j).add (ih i (j+1))

/-- Every positive derivative of the relative gain is given by the product rule. -/
theorem derivatives_gain (n : ℕ) (t : ℝ) :
    iteratedDeriv (n+1) (gain lam ψ) t = terms lam ψ (n+1) 0 0 t := by
  induction n generalizing t with
  | zero =>
    have hg : gain lam ψ = fun x => terms lam ψ 0 0 0 x - 1 := by
      funext x
      simp [gain,terms,entry,Complex.mul_conj]
    rw [hg, iteratedDeriv_one]
    exact ((next lam ψ 0 0 0 t).sub_const 1).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (next lam ψ (n+1) 0 0 t).deriv

/-- The fourth derivative, with all terms of Eq. (185), collected in real pairs. -/
theorem fourth (t : ℝ) :
    iteratedDeriv 4 (gain lam ψ) t = 2 * entry lam ψ 0 4 t +
      8 * entry lam ψ 1 3 t + 6 * entry lam ψ 2 2 t := by
  rw [derivatives_gain lam ψ 3]
  norm_num [terms]
  rw [symmetric lam ψ 4 0, symmetric lam ψ 3 1]
  ring

end Qatlib.Papers.ImagDBrak24.MainResults.FactorProduct
