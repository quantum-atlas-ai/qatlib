/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.UpperTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Concentration of the perturbation in the true Hamming ground state

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}


namespace Tail

/-- The deviation is confined to the strict upper tail. -/
def Agrees (f : Reg n → ℝ) (ε : ℝ) : Prop :=
  ∀ x, weightPot x ≤ (1/2+ε)*n → f x = weightPot x

/-- The maximal absolute cost correction is the relevant energy scale. -/
def Controlled (f : Reg n → ℝ) (M : ℝ) : Prop :=
  ∀ x, |f x - weightPot x| ≤ M

/-- Only the high-coordinate summands can contribute to the correction. -/
theorem restrict (ha : Agrees f ε) (s : ℝ) :
    Crossing.mass f s = ∑ x ∈ high n ε,
      ((f x - weightPot x) * Crossing.trialVector n s x)^2 := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro x _ hx
  have hw : weightPot x ≤ (1/2+ε)*n := by simpa [high] using hx
  simp [ha x hw]

/-- Uniform exponentially small squared error, with no factor for the number of high words. -/
theorem squared (ha : Agrees f ε) (hc : Controlled f M) (he : 0 ≤ ε)
    (hs : s ∈ Icc (0:ℝ) 1) :
    Crossing.mass f s ≤ M^2 * Real.exp (-2*n*ε^2) := by
  rw [restrict ha]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ground_tail n he hs) (sq_nonneg M))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_pow]
  have h := pow_le_pow_left₀ (abs_nonneg _) (hc x) 2
  rw [sq_abs] at h
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- Physical amplitude error in equation (6), prior to the interpolation multiplier. -/
theorem root_bound (ha : Agrees f ε) (hc : Controlled f M) (he : 0 ≤ ε)
    (hs : s ∈ Icc (0:ℝ) 1) :
    Real.sqrt (Crossing.mass f s) ≤ M * Real.exp (-n*ε^2) := by
  have hm := (abs_nonneg _).trans (hc (ZeroStr n))
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (Crossing.mass_nonneg _ _), mul_pow, sq (Real.exp _), ← Real.exp_add]
  rw [show -(n:ℝ)*ε^2 + -n*ε^2 = -2*n*ε^2 by ring]
  exact squared ha hc he hs

/-- For any real cost correction the norm in the original complex register is
exactly the square root used by the midpoint test. -/
theorem physical (f : Reg n → ℝ) (s : ℝ) :
    ‖(WithLp.toLp 2 ((costHamiltonian f - costHamiltonian weightPot) *ᵥ
        Hamming.vector n s) : EuclideanSpace ℂ (Reg n))‖ = Real.sqrt (Crossing.mass f s) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Crossing.mass]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  change ‖((costHamiltonian f - costHamiltonian weightPot) *ᵥ Hamming.vector n s) x‖^2 = _
  rw [costHamiltonian, costHamiltonian, sub_mulVec, Pi.sub_apply, mulVec_diagonal,
    mulVec_diagonal, ← sub_mul, ← Complex.ofReal_sub, ← Crossing.coordinate,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Signed high-weight costs need no symmetry and no nondegeneracy at the final minimum. -/
theorem minimum [NeZero n] (ha : Agrees f ε) (hc : Controlled f M) (he : 0 ≤ ε)
    {y : Reg n} (hy : f y < 0) :
    Crossing.minimumGap f ≤ 2 * (M * Real.exp (-n*ε^2)) := by
  have hz : weightPot (ZeroStr n) = 0 := by simp [weightPot, boolWeight, ZeroStr]
  have ht := ha (ZeroStr n) (by rw [hz]; positivity)
  rw [hz] at ht
  exact Crossing.small ht (hy.trans_eq ht.symm) fun _ hs => root_bound ha hc he hs

end Tail

end Qatlib.Papers.AdiabPower02.MainResults.Physical
