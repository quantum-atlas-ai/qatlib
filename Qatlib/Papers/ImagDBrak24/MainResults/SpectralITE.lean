/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.GeometricFidelity
public import Qatlib.Papers.RiemannQITE25.MainResults.PureFlow

@[expose] public section

/-!
# Pure-state imaginary-time fidelity in spectral coordinates

For a diagonal Hamiltonian we compute the normalization and the
ground amplitude from the matrix exponential of Equation (32).
Keeping the spectral weights in Equations (50)–(53) gives a gap
bound without any counting assumption on excited energies.
See arXiv:2412.04554v2, Section II D.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.SpectralITE

open Matrix NormedSpace
open Qatlib.Concepts.ImaginaryFlow.Normalize
open Qatlib.Papers.RiemannQITE25.MainResults.PureFlow
open Qatlib.Foundations.PureStateMath.BornBridge

variable {d : ℕ} {lam : Fin d → ℝ} {ψ : Fin d → ℂ} {z : Fin d} {t Δ : ℝ}

/-- Raw spectral amplitudes before normalization. -/
theorem raw_component (lam : Fin d → ℝ) (ψ : Fin d → ℂ) (t : ℝ) (i : Fin d) :
    (rawState (diagHam lam) (WithLp.toLp 2 ψ) t).ofLp i =
      (Real.exp (-t * lam i) : ℂ) * ψ i := by
  rw [rawState_complex_scalar, diagHam, ← diagonal_smul, exp_diagonal, Pi.exp_def]
  simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Complex.ofReal_exp,
    Complex.exp_eq_exp_ℂ, Complex.ofReal_mul, Complex.ofReal_neg]

/-- Squared amplitude at a given energy in the raw exponential state. -/
theorem raw_weight (lam : Fin d → ℝ) (ψ : Fin d → ℂ) (t : ℝ) (i : Fin d) :
    weight (rawState (diagHam lam) (WithLp.toLp 2 ψ) t).ofLp i =
      Real.exp (-2 * t * lam i) * weight ψ i := by
  rw [weight, raw_component, Complex.normSq_mul, Complex.normSq_ofReal, ← Real.exp_add,
    show -t * lam i + -t * lam i = -2 * t * lam i by ring, weight]

/-- The squared norm in the denominator of Equation (50). -/
def mass (lam : Fin d → ℝ) (ψ : Fin d → ℂ) (t : ℝ) : ℝ :=
  ∑ i, Real.exp (-2 * t * lam i) * weight ψ i

/-- Equation (51), derived directly on the exponential rather than
assuming a spectral probability model. -/
theorem norm_sq (lam : Fin d → ℝ) (ψ : Fin d → ℂ) (t : ℝ) :
    ‖rawState (diagHam lam) (WithLp.toLp 2 ψ) t‖ ^ 2 = mass lam ψ t := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← raw_weight lam ψ t i, weight, Complex.normSq_eq_norm_sq]

/-- Equation (50) with the actual normalized imaginary-time trajectory. -/
theorem fidelity_exact (lam : Fin d → ℝ) (ψ : Fin d → ℂ) (z : Fin d) (t : ℝ) :
    fidelity (basisVec z) (trajectory (diagHam lam) (WithLp.toLp 2 ψ) t).ofLp =
      Real.exp (-2 * t * lam z) * weight ψ z / mass lam ψ t := by
  let v := rawState (diagHam lam) (WithLp.toLp 2 ψ) t
  rw [fidelity_basisVec, ← norm_sq, ← raw_weight lam ψ t z]
  change Complex.normSq (((‖v‖⁻¹ : ℝ) : ℂ) * v.ofLp z) = Complex.normSq (v.ofLp z) / ‖v‖ ^ 2
  rw [Complex.normSq_mul, Complex.normSq_ofReal, pow_two, div_eq_inv_mul, mul_inv]

/-- Excited spectral mass is discounted by at least the gap. -/
theorem mass_bound (hψ : IsState ψ) (ht : 0 ≤ t) (hgap : ∀ i, i ≠ z → Δ ≤ lam i - lam z) :
    mass lam ψ t ≤ Real.exp (-2 * t * lam z) *
      (weight ψ z + Real.exp (-2 * t * Δ) * (1 - weight ψ z)) := by
  have hm : ∑ i ∈ Finset.univ.erase z, weight ψ i = 1 - weight ψ z := by
    rw [← show ∑ i, weight ψ i = 1 from hψ]
    exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ z))
  unfold mass
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z), add_comm, mul_add,
    ← hm, ← mul_assoc, ← Real.exp_add, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (weight_nonneg _ _)
  linarith only [mul_le_mul_of_nonneg_left (hgap i (Finset.mem_erase.mp hi).1) ht]

/-- A positive initial ground component keeps the denominator strictly positive. -/
theorem mass_pos (lam : Fin d → ℝ) (t : ℝ) (hinit : 0 < weight ψ z) :
    0 < mass lam ψ t := by
  refine (mul_pos (Real.exp_pos (-2 * t * lam z)) hinit).trans_le ?_
  exact Finset.single_le_sum (f := fun i => Real.exp (-2 * t * lam i) * weight ψ i)
    (fun i _ => mul_nonneg (Real.exp_pos _).le (weight_nonneg _ i)) (Finset.mem_univ z)

/-- Ground-state fidelity with the actual total excited probability retained.
The energy origin can be arbitrary. -/
theorem gap_fidelity (hψ : IsState ψ) (ht : 0 ≤ t) (hgap : ∀ i, i ≠ z → Δ ≤ lam i - lam z)
    (hinit : 0 < weight ψ z) :
    weight ψ z / (weight ψ z + Real.exp (-2 * t * Δ) * (1 - weight ψ z)) ≤
      fidelity (basisVec z) (trajectory (diagHam lam) (WithLp.toLp 2 ψ) t).ofLp := by
  have hr := sub_nonneg.mpr (weight_le_one hψ z)
  rw [fidelity_exact, div_le_div_iff₀ (by positivity) (mass_pos lam t hinit)]
  exact (mul_le_mul_of_nonneg_left (mass_bound hψ ht hgap) hinit.le).trans_eq (by ring)

end Qatlib.Papers.ImagDBrak24.MainResults.SpectralITE
