/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ReadoutMass
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Driven
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CornerGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An error budget charged only on modified energies of the reference state

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Motion

/-- The exact contribution of each word to the perturbation action. -/
theorem impact (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1)
    (v : QState (Reg n)) (x : Reg n) :
    ‖((Hamming.path f s - Hamming.path weightPot s) *ᵥ v) x‖ =
      s * |f x - weightPot x| * ‖v x‖ := by
  rw [component, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hs.1]

/-- The action on a vector is controlled by the total mass on the modified event.
The event need not be an eigenspace and the vector need not be normalized. -/
theorem action_bound (ha : Tail.Agrees f ε) (hc : Tail.Controlled f M)
    (hs : s ∈ Icc (0:ℝ) 1) (v : QState (Reg n)) :
    Real.sqrt (nrmSq ((Hamming.path f s - Hamming.path weightPot s) *ᵥ v)) ≤
      M * Real.sqrt (chance (Tail.high n ε) v) := by
  have hm := (abs_nonneg _).trans (hc (ZeroStr n))
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (nrmSq_nonneg _), mul_pow, Real.sq_sqrt (chance_nonneg _ _)]
  unfold nrmSq chance
  rw [Finset.mul_sum]
  let A := (Hamming.path f s - Hamming.path weightPot s) *ᵥ v
  refine le_trans (b := ∑ x ∈ Tail.high n ε, ‖A x‖^2) ?_ ?_
  · apply le_of_eq
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hx
    have hw : weightPot x ≤ (1/2+ε)*n := by simpa [Tail.high] using hx
    simp [A, impact f hs, ha x hw]
  · refine Finset.sum_le_sum fun x _ => ?_
    change ‖((Hamming.path f s - Hamming.path weightPot s) *ᵥ v) x‖^2 ≤ _
    rw [impact f hs, mul_pow, BornProb]
    have he := (mul_le_of_le_one_left (abs_nonneg (f x-weightPot x)) hs.2).trans (hc x)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hs.1 (abs_nonneg _)) he 2) (sq_nonneg _)

/-- A one-point perturbation gives the product of elapsed fraction, cost change
and the true amplitude at that point. -/
theorem corner_action (hs : s ∈ Icc (0:ℝ) 1) (v : QState (Reg n)) :
    Real.sqrt (nrmSq ((Hamming.path perturbedPot s - Hamming.path weightPot s) *ᵥ v)) =
      s * (n+1:ℝ) * ‖v (allOnes n)‖ := by
  unfold nrmSq
  rw [Finset.sum_eq_single (allOnes n)]
  · rw [Real.sqrt_sq (norm_nonneg _), impact _ hs, Crossing.difference, ite_eq_left rfl,
      abs_neg, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  · intro x _ hx
    simp [impact _ hs, Crossing.difference, hx]
  · simp

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
