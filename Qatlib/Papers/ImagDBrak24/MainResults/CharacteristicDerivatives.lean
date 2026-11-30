/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.ReducedStateUpdate
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Uniform bounds on DB-QITE characteristic derivatives

[GluzaEtAl2024ImagDBrak], Lemma 15, in the
[versioned preprint](https://arxiv.org/abs/2412.04554v2).
In a Hamiltonian eigenbasis, differentiating the characteristic function multiplies
each spectral phase by a power of its imaginary frequency. The resulting bounds use
the Euclidean operator norm of the Hamiltonian power. A designated zero-energy
coordinate drops out at positive derivative orders, giving the infidelity factor.
-/

public section

namespace Qatlib.Papers.ImagDBrak24

open Matrix
open Qatlib.Papers.ImagDBrak24.MainResults
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spectral sum for the characteristic function after any number of real-time
derivatives, including order zero. -/
theorem iterated_deriv_char_fun (lam : ι → ℝ) (ψ : ι → ℂ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (charFun lam ψ) t =
      ∑ i, (weight ψ i : ℂ) * (Complex.I * (lam i : ℂ)) ^ n *
        Complex.exp ((t : ℂ) * (Complex.I * (lam i : ℂ))) := by
  induction n generalizing t with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, mul_one, charFun, vdot,
      diagonal_unitary_evolve_mul_vec]
    apply Finset.sum_congr rfl
    intro i _
    unfold weight
    rw [← star_mul_self_eq_normSq]
    ring
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro i _
    let z : ℂ := Complex.I * (lam i : ℂ)
    have h := ((Complex.hasDerivAt_exp ((t : ℂ) * z)).comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).mul_const z)).comp_ofReal.const_mul
        ((weight ψ i : ℂ) * z ^ n)
    simpa only [z, Function.comp_apply, id_eq, one_mul, pow_succ,
      mul_assoc, mul_left_comm, mul_comm] using h

/-- The contribution of one spectral coordinate is bounded by its probability
weight times the Euclidean operator norm of the Hamiltonian power. -/
private theorem norm_spectral_term_le (lam : ι → ℝ) (ψ : ι → ℂ) (n : ℕ) (t : ℝ) (i : ι) :
    ‖(weight ψ i : ℂ) * (Complex.I * (lam i : ℂ)) ^ n *
        Complex.exp ((t : ℂ) * (Complex.I * (lam i : ℂ)))‖ ≤
      weight ψ i * ‖diagHam lam ^ n‖ := by
  have hphase : ‖Complex.exp ((t : ℂ) * (Complex.I * (lam i : ℂ)))‖ = 1 := by
    rw [show (t : ℂ) * (Complex.I * (lam i : ℂ)) = ((t * lam i : ℝ) : ℂ) * Complex.I by
      push_cast
      ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hphase, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg ψ i)]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg ψ i)
  rw [diagHam, diagonal_pow, l2_opNorm_diagonal, norm_pow, norm_mul, Complex.norm_I, one_mul]
  rw [← norm_pow]
  exact norm_le_pi_norm ((fun j => (lam j : ℂ)) ^ n) i

/-- Every real-time derivative of a normalized state's characteristic function is
bounded by the spectral norm of the corresponding Hamiltonian power, uniformly in time. -/
theorem norm_iterated_deriv_char_fun_le (lam : ι → ℝ) (ψ : ι → ℂ) (hψ : IsState ψ)
    (n : ℕ) : ∀ t : ℝ, ‖iteratedDeriv n (charFun lam ψ) t‖ ≤ ‖diagHam lam ^ n‖ := by
  intro t
  rw [iterated_deriv_char_fun]
  calc
    _ ≤ ∑ i, ‖(weight ψ i : ℂ) * (Complex.I * (lam i : ℂ)) ^ n *
        Complex.exp ((t : ℂ) * (Complex.I * (lam i : ℂ)))‖ := norm_sum_le _ _
    _ ≤ ∑ i, weight ψ i * ‖diagHam lam ^ n‖ :=
      Finset.sum_le_sum fun i _ => norm_spectral_term_le lam ψ n t i
    _ = _ := by rw [← Finset.sum_mul, sum_weight, hψ, one_mul]

/-- At every positive derivative order, a zero-energy coordinate contributes nothing.
The spectral norm bound is therefore multiplied by the mass off that coordinate,
which is the infidelity with the corresponding basis state. -/
theorem norm_iterated_deriv_char_fun_le_infidelity (lam : ι → ℝ) (ψ : ι → ℂ)
    (hψ : IsState ψ) (ground : ι) (hground : lam ground = 0) {n : ℕ} (hn : 0 < n) :
    ∀ t : ℝ, ‖iteratedDeriv n (charFun lam ψ) t‖ ≤
      (1 - fidelity (basisVec ground) ψ) * ‖diagHam lam ^ n‖ := by
  intro t
  classical
  let f (i : ι) := (weight ψ i : ℂ) * (Complex.I * (lam i : ℂ)) ^ n *
    Complex.exp ((t : ℂ) * (Complex.I * (lam i : ℂ)))
  have hzero : f ground = 0 := by simp [f, hground, zero_pow (Nat.ne_of_gt hn)]
  have hfid : fidelity (basisVec ground) ψ = weight ψ ground := by
    simp [fidelity, vdot, basisVec, weight, apply_ite, ite_mul]
  have hmass := Finset.sum_erase_add (s := Finset.univ) (f := weight ψ)
    (Finset.mem_univ ground)
  rw [sum_weight, hψ] at hmass
  rw [iterated_deriv_char_fun, hfid]
  change ‖∑ i, f i‖ ≤ _
  rw [← Finset.sum_erase (s := Finset.univ) (f := f) (a := ground) hzero]
  calc
    _ ≤ ∑ i ∈ Finset.univ.erase ground, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.univ.erase ground, weight ψ i * ‖diagHam lam ^ n‖ :=
      Finset.sum_le_sum fun i _ => norm_spectral_term_le lam ψ n t i
    _ = _ := by rw [← Finset.sum_mul, eq_sub_of_add_eq hmass]

end Qatlib.Papers.ImagDBrak24
