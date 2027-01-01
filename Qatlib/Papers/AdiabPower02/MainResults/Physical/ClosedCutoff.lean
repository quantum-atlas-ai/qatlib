/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.TailMass
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.MotionTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The inclusive weight cutoff preceding equation (3)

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

/-- Section 7.1 includes strings right at the threshold. Equation (4) later
restricts perturbations to the strict subset. -/
def atLeast (n : ℕ) (ε : ℝ) := Finset.univ.filter fun x : Reg n => (1/2+ε)*n ≤ weightPot x

/-- A Chernoff estimate for every subset on or above the threshold. No
rounding assumption is needed even when the threshold is an integer. -/
theorem subset_bound {p : Bool → ℝ} (he : 0 ≤ ε) (ha : ∀ b, 0 ≤ p b)
    (h : p true + p false = 1) (hp : p true ≤ 1/2) {U : Finset (Reg n)}
    (hu : U ⊆ atLeast n ε) :
    ∑ x ∈ U, probability p x ≤ Real.exp (-2 * n * ε^2) := by
  have hn (x : Reg n) : 0 ≤ probability p x :=
    Finset.prod_nonneg fun i _ => ha (x i)
  have ht : 0 ≤ 2*ε := by positivity
  apply le_of_mul_le_mul_right _ (Real.exp_pos (4*n*ε^2))
  rw [← Real.exp_add, Finset.sum_mul,show -2*n*ε^2+4*n*ε^2 =
    (n:ℝ)*((2*ε)^2/2) by ring]
  refine le_trans ?_ (estimate n ha h hp ht)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
    fun i _ _ => mul_nonneg (hn i) (Real.exp_pos _).le)
  refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hn x)
  have hw : (1/2+ε)*n ≤ weightPot x := (Finset.mem_filter.mp (hu hx)).2
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hw ht]

/-- Full Born mass of the high-weight subspace in the physical product ground state. -/
theorem inclusive_ground (n : ℕ) (he : 0 ≤ ε) (hs : s ∈ Icc (0:ℝ) 1) :
    ∑ x ∈ atLeast n ε, BornProb (Hamming.vector n s) x ≤ Real.exp (-2 * n * ε^2) := by
  simp only [BornProb,← Crossing.coordinate,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← exact_probability]
  refine subset_bound he (fun _ => sq_nonneg _) (Hamming.circle hs) ?_ (Finset.Subset.refl _)
  change (IndependentBit.oneAmplitude s)^2 ≤ 1/2
  rw [Hamming.amp]
  exact amp1_sq_le_half hs.1 hs.2

/-- Even the actual evolving unperturbed state satisfies the inclusive estimate. -/
theorem inclusive_motion (n : ℕ) {T : ℝ} (hT : 0 < T) (he : 0 ≤ ε)
    (hs : s ∈ Icc (0:ℝ) 1) :
    ∑ x ∈ atLeast n ε, BornProb (IndependentRegister.run n T (s*T)) x ≤
      Real.exp (-2 * n * ε^2) := by
  simp_rw [Motion.product_law hT hs]
  exact subset_bound (p := fun b => BornProb (Motion.bit T s) b) he
    (fun _ => bornProb_nonneg _ _) (Motion.normalized T hs)
    (Motion.bias T hs) (Finset.Subset.refl _)

end Tail

end Qatlib.Papers.AdiabPower02.MainResults.Physical
