/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.GeometricFidelity
public import Qatlib.Papers.ImagDBrak24.MainResults.CharacteristicDerivatives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The ground-state factor in DB-QITE

Equations (168)–(172) and (188)–(192) of arXiv:2412.04554v2 use
a scalar g(t) multiplying the ground coordinate. We derive all its
derivatives directly from the two real frequencies per spectral term.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.GroundFactor

open Matrix
open Qatlib.Papers.ImagDBrak24
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Multiplicative factor on a zero-energy eigenvector, Eq. (172). -/
def g (lam : ι → ℝ) (ψ : ι → ℂ) (t : ℝ) : ℂ :=
  1 + (Complex.exp ((t:ℂ)*Complex.I) - 1) * charFun lam ψ (-t)

/-- The actual three-factor update acts on the ground amplitude by g. -/
theorem coordinate {lam : ι → ℝ} {ψ : ι → ℂ} (hψ : IsState ψ) {z : ι}
    (hz : lam z = 0) (s : ℝ) :
    dbqiteNext lam s ψ z = g lam ψ (Real.sqrt s) * ψ z := by
  rw [dbqite_next_eq_characteristic_update lam s ψ hψ, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, diagonal_unitary_evolve_mul_vec, hz]
  simp [g]
  ring

/-- One Fourier mode and its n-th derivative. -/
def mode (x : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (Complex.I * (x:ℂ))^n * Complex.exp ((t:ℂ) * (Complex.I * (x:ℂ)))

/-- Each spectral component contributes two modes with frequency difference one. -/
def term (x : ℝ) (n : ℕ) (t : ℝ) : ℂ := mode (1-x) n t - mode (-x) n t

/-- The constant part and the finite sum of differentiated spectral terms. -/
def expansion (lam : ι → ℝ) (ψ : ι → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (if n = 0 then 1 else 0) + ∑ i, (weight ψ i : ℂ) * term (lam i) n t

omit [DecidableEq ι] in
/-- The expansion differentiates term by term at every order. -/
theorem derivative (lam : ι → ℝ) (ψ : ι → ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (expansion lam ψ n) (expansion lam ψ (n+1) t) t := by
  have h (x : ℝ) : HasDerivAt (mode x n) (mode x (n+1) t) t := by
    let z := Complex.I * (x:ℂ)
    have hd := ((Complex.hasDerivAt_exp ((t:ℂ)*z)).comp (t:ℂ)
      ((hasDerivAt_id (t:ℂ)).mul_const z)).comp_ofReal.const_mul (z^n)
    unfold mode
    simpa only [z,Function.comp_def,id_eq,one_mul,mul_one,pow_succ,mul_assoc,mul_left_comm,
      mul_comm] using hd
  have he : HasDerivAt (fun y => ∑ i, (weight ψ i : ℂ) * term (lam i) n y)
      (∑ i, (weight ψ i : ℂ) * term (lam i) (n+1) t) t :=
    HasDerivAt.fun_sum fun i _ => ((h (1-lam i)).sub (h (-lam i))).const_mul _
  unfold expansion
  simpa only [Nat.succ_ne_zero, ↓reduceIte, zero_add] using
    he.const_add (if n = 0 then (1:ℂ) else 0)

/-- The expansion is the actual iterated derivative of the paper's scalar. -/
theorem derivatives (lam : ι → ℝ) (ψ : ι → ℂ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (g lam ψ) t = expansion lam ψ n t := by
  induction n generalizing t with
  | zero =>
    have hc := iterated_deriv_char_fun lam ψ 0 (-t)
    simp only [iteratedDeriv_zero, pow_zero, mul_one] at hc
    rw [iteratedDeriv_zero, g, hc, expansion, ite_eq_left rfl, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    let b := ((-t : ℝ) : ℂ) * (Complex.I * (lam i:ℂ))
    have he : (t:ℂ) * (Complex.I * ((1 - lam i : ℝ):ℂ)) = (t:ℂ)*Complex.I + b := by
      unfold b
      push_cast
      ring
    have hn : (t:ℂ) * (Complex.I * ((-lam i : ℝ):ℂ)) = b := by
      unfold b
      push_cast
      ring
    simp only [term, mode, he, hn, pow_zero, one_mul, Complex.exp_add]
    unfold b
    ring
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (derivative lam ψ n t).deriv

/-- With a normalized input the first derivative at the origin has
unit modulus, regardless of how small the infidelity is. -/
theorem slope_zero (lam : ι → ℝ) {ψ : ι → ℂ} (hψ : IsState ψ) :
    deriv (g lam ψ) 0 = Complex.I := by
  have he (x : ℝ) : term x 1 0 = Complex.I := by
    simp [term, mode]
    ring
  unfold IsState at hψ
  rw [← iteratedDeriv_one, derivatives, expansion]
  simp only [one_ne_zero, ↓reduceIte, he, ← Finset.sum_mul, ← Complex.ofReal_sum,
    sum_weight, hψ, Complex.ofReal_one, one_mul, zero_add]

end Qatlib.Papers.ImagDBrak24.MainResults.GroundFactor
