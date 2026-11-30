/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Leakage from an orthogonal Hamiltonian cutoff

[KuwaharaVuSaito2024], Lemma 25, estimates the pure-state error from replacing a
Hamiltonian by its compression. We work with bounded operators on a complex
Hilbert space, including the paper's finite occupation cutoffs. Multiplication by
`i` is absorbed into the skew-adjoint generator. The off-block coupling retains
the full generator, so the estimate needs no separate hopping/potential split.
It does not estimate the leakage terms from lattice geometry or low density.
See [arXiv:2206.14736v3](https://arxiv.org/abs/2206.14736v3).
-/

set_option autoImplicit false
noncomputable section

open NormedSpace

namespace Qatlib.Papers.LightConeBos22.MainResults

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local instance : NormedAlgebra ℚ (E →L[ℂ] E) :=
  .restrictScalars ℚ ℂ _

/-- The exponential of a real multiple of a skew-adjoint generator acts as a contraction. -/
private theorem norm_exp_apply_le (A : E →L[ℂ] E) (hA : star A = -A) (s : ℝ) (x : E) :
    ‖exp (s • A) x‖ ≤ ‖x‖ := by
  have hu : exp (s • A) ∈ unitary (E →L[ℂ] E) :=
    exp_mem_unitary_of_mem_skewAdjoint (by
      change star (s • A) = -(s • A)
      rw [star_smul, star_trivial, hA, smul_neg])
  have h := Unitary.star_mul_self_of_mem hu
  have hinner := ContinuousLinearMap.adjoint_inner_left (exp (s • A)) x (exp (s • A) x)
  rw [show (exp (s • A)).adjoint (exp (s • A) x) = x from
    congrArg (fun T : E →L[ℂ] E => T x) h] at hinner
  have hsq : ‖exp (s • A) x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg (RCLike.re (K := ℂ)) hinner.symm
  nlinarith [norm_nonneg (exp (s • A) x), norm_nonneg x]

/-- The complementary component of the compressed propagator is stationary. -/
private theorem complement_exp_compression (P A : E →L[ℂ] E) (hP : P * P = P)
    (t : ℝ) (x : E) :
    (1 - P) (exp (t • (P * A * P)) x) = (1 - P) x := by
  let B := P * A * P
  let ev := (ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ
  have hz : (1 - P) * B = 0 := by
    dsimp [B]
    rw [sub_mul, one_mul, ← mul_assoc P (P * A) P, ← mul_assoc P P A, hP, sub_self]
  have hd (s : ℝ) :
      HasDerivAt (fun r : ℝ => (1 - P) (exp (r • B) x)) 0 s := by
    have h := (hasDerivAt_const s ev).clm_apply
      ((hasDerivAt_exp_smul_const' B s).const_mul (1 - P))
    simp only [zero_apply, zero_add] at h
    rw [← mul_assoc, hz, zero_mul] at h
    change HasDerivAt (fun r : ℝ => (1 - P) (exp (r • B) x)) (ev 0) s at h
    simpa only [map_zero] using h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (continuous_const.intervalIntegrable 0 t)
  have hend : 0 = (1 - P) (exp (t • B) x) - (1 - P) x := by
    simpa only [intervalIntegral.integral_zero, zero_smul, exp_zero,
      one_apply_eq_self] using h
  exact sub_eq_zero.mp hend.symm

/-- The Euclidean error of the compressed propagator on a vector is bounded by
the complementary components at the endpoints and the integrated coupling
from the discarded subspace into the retained subspace. This is the
propagator estimate in [KuwaharaVuSaito2024], Lemma 25. -/
public theorem compression_propagator_error (P A : E →L[ℂ] E)
    (hP : P * P = P) (hPstar : star P = P) (hA : star A = -A)
    (t : ℝ) (ht : 0 ≤ t) (x : E) :
    ‖exp (t • A) x - exp (t • (P * A * P)) x‖ ≤
      ‖(1 - P) (exp (t • A) x)‖ + ‖(1 - P) x‖ +
        ∫ s in 0..t, ‖(P * A * (1 - P)) (exp ((t - s) • A) x)‖ := by
  let B := P * A * P
  let C := P * A * (1 - P)
  let ev := (ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ
  let F (s : ℝ) := ev (exp (s • B) * P * exp ((t - s) • A))
  let D (s : ℝ) := ev (exp (s • B) * C * exp ((t - s) • A))
  have hBP : B * P = B := by dsimp [B]; rw [mul_assoc (P * A), hP]
  have hB : star B = -B := by dsimp [B]; simp [star_mul, hPstar, hA, mul_assoc]
  have hcomm : Commute P B := by
    change P * B = B * P
    rw [hBP]
    dsimp [B]
    rw [← mul_assoc P (P * A), ← mul_assoc P P A, hP]
  have hd (s : ℝ) : HasDerivAt F (-D s) s := by
    have hlin : HasDerivAt (fun r : ℝ => t - r) (-1) s :=
      (hasDerivAt_id s).const_sub t
    have hr := (hasDerivAt_exp_smul_const' A (t - s)).scomp s hlin
    rw [neg_one_smul] at hr
    have hl := (hasDerivAt_exp_smul_const B s).mul_const P
    have hderiv := (hasDerivAt_const s ev).clm_apply (hl.mul hr)
    simp only [zero_apply, zero_add, Function.comp_apply] at hderiv
    have hmatrix :
        exp (s • B) * B * P * exp ((t - s) • A) +
          exp (s • B) * P * -(A * exp ((t - s) • A)) =
          -(exp (s • B) * C * exp ((t - s) • A)) := by
      rw [mul_assoc (exp (s • B)) B P, hBP]
      dsimp only [B, C]
      noncomm_ring
    change HasDerivAt F (ev (_ + _)) s at hderiv
    rw [hmatrix, map_neg] at hderiv
    exact hderiv
  have hD : Continuous D := ev.continuous.comp (by fun_prop)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (hD.neg.intervalIntegrable 0 t)
  have hp :
      P (exp (t • A) x - exp (t • B) x) = ∫ s in 0..t, D s := by
    rw [intervalIntegral.integral_neg] at hFTC
    have hcomm' := (hcomm.smul_right t).exp_right.eq
    have he (M : E →L[ℂ] E) : ev M = M x := rfl
    simp only [F, sub_self, sub_zero, zero_smul, exp_zero, one_mul, mul_one, he] at hFTC
    rw [← hcomm'] at hFTC
    simpa only [neg_sub, mul_apply_eq_comp, Function.comp_apply, map_sub] using
      (neg_eq_iff_eq_neg.mp hFTC).symm
  have hcut : (1 - P) (exp (t • B) x) = (1 - P) x :=
    complement_exp_compression P A hP t x
  have hsum : exp (t • A) x - exp (t • B) x =
      ((1 - P) (exp (t • A) x) - (1 - P) x) + (∫ s in 0..t, D s) := by
    rw [← hcut, ← hp, ← map_sub, ← add_apply, sub_add_cancel, one_apply_eq_self]
  have hnorm : ‖∫ s in 0..t, D s‖ ≤ ∫ s in 0..t, ‖C (exp ((t - s) • A) x)‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le ht
    · exact Filter.Eventually.of_forall fun s _ => norm_exp_apply_le B hB s _
    · exact (by fun_prop : Continuous (fun s : ℝ => ‖C (exp ((t - s) • A) x)‖)).intervalIntegrable 0 t
  rw [hsum]
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) hnorm)

/-- The finite-cutoff pure-state Heisenberg error of [KuwaharaVuSaito2024],
Lemma 25. The first comparison acts on the observable applied to the
Schrödinger-evolved state, and the second acts directly on the input state
with the opposite generator. The two right-hand integrals measure the
off-block coupling on the respective trajectories. -/
public theorem compression_heisenberg_error (P A O : E →L[ℂ] E)
    (hP : P * P = P) (hPstar : star P = P) (hA : star A = -A) (hO : ‖O‖ ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (x : E) :
    let B := P * A * P
    let y := O (exp (t • (-A)) x)
    ‖exp (t • A) y - exp (t • B) (O (exp (t • (-B)) x))‖ ≤
      (‖(1 - P) (exp (t • A) y)‖ + ‖(1 - P) y‖ +
        ∫ s in 0..t, ‖(P * A * (1 - P)) (exp ((t - s) • A) y)‖) +
      (‖(1 - P) (exp (t • (-A)) x)‖ + ‖(1 - P) x‖ +
        ∫ s in 0..t, ‖(P * (-A) * (1 - P)) (exp ((t - s) • (-A)) x)‖) := by
  dsimp only
  let B := P * A * P
  have hB : star B = -B := by dsimp [B]; simp [star_mul, hPstar, hA, mul_assoc]
  have hneg : P * (-A) * P = -B := by simp [B]
  have hf := compression_propagator_error P A hP hPstar hA t ht (O (exp (t • (-A)) x))
  have hb := compression_propagator_error P (-A) hP hPstar (by rw [star_neg, hA]) t ht x
  rw [hneg] at hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ (exp (t • B) (O (exp (t • (-A)) x))) _).trans
    (add_le_add hf ?_)
  rw [← map_sub, ← map_sub]
  exact (norm_exp_apply_le B hB t _).trans
    (((O.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hO)).trans hb)

end Qatlib.Papers.LightConeBos22.MainResults
