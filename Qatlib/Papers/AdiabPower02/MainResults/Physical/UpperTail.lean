/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.TiltedBits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The high-weight projection bound for a full product vector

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

/-- The coordinates on which a cost in equation (4) can differ from Hamming weight. -/
def high (n : ℕ) (ε : ℝ) : Finset (Reg n) :=
  Finset.univ.filter (fun x => (1/2+ε)*n < weightPot x)

/-- A qubit-product upper tail in the author's strict weight convention. -/
theorem concentration (n : ℕ) {p : Bool → ℝ} (he : 0 ≤ ε)
    (ha : ∀ b, 0 ≤ p b) (h : p true + p false = 1) (hp : p true ≤ 1/2) :
    ∑ x ∈ high n ε, probability p x ≤ Real.exp (-2 * n * ε^2) := by
  have hn (x : Reg n) : 0 ≤ probability p x :=
    Finset.prod_nonneg fun i _ => ha (x i)
  have ht : 0 ≤ 2*ε := by positivity
  apply le_of_mul_le_mul_right _ (Real.exp_pos (4*n*ε^2))
  rw [← Real.exp_add, Finset.sum_mul, show -2*n*ε^2+4*n*ε^2 =
    (n:ℝ)*((2*ε)^2/2) by ring]
  refine le_trans ?_ (estimate n ha h hp ht)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (high n ε))
    fun i _ _ => mul_nonneg (hn i) (Real.exp_pos _).le)
  refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hn x)
  have hw : (1/2+ε)*n < weightPot x := (Finset.mem_filter.mp hx).2
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hw.le ht]

/-- One-bit probabilities in the ground vector. -/
def law (s : ℝ) (b : Bool) : ℝ :=
  (if b then IndependentBit.oneAmplitude s else IndependentBit.zeroAmplitude s)^2

/-- The one-bit product law is exactly the physical mass in each row. -/
theorem exact_probability (s : ℝ) (x : Reg n) :
    probability (law s) x = (Crossing.trialVector n s x)^2 := by
  simp only [probability, law, Crossing.trialVector, Finset.prod_pow]

/-- The ground vector places exponentially little squared mass on the modified rows. -/
theorem ground_tail (n : ℕ) (he : 0 ≤ ε) (hs : s ∈ Icc (0:ℝ) 1) :
    ∑ x ∈ high n ε, Crossing.trialVector n s x ^ 2 ≤ Real.exp (-2 * n * ε^2) := by
  simp_rw [← exact_probability]
  refine concentration n he (fun _ => sq_nonneg _) (Hamming.circle hs) ?_
  change (IndependentBit.oneAmplitude s)^2 ≤ 1/2
  rw [Hamming.amp]
  exact amp1_sq_le_half hs.1 hs.2

end Tail

end Qatlib.Papers.AdiabPower02.MainResults.Physical
