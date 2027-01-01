/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Bracket
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.MinimumGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A small-gap theorem for errors weighted by the product ground state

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


namespace Crossing

/-- Squared norm of the diagonal correction on the unperturbed unit vector.
The factor s for the position along the interpolation is kept separate. -/
def mass (f : Reg n → ℝ) (s : ℝ) : ℝ :=
  ∑ x, ((f x - weightPot x) * trialVector n s x)^2

/-- Positivity of the residual cost without sign conditions on the perturbation. -/
theorem mass_nonneg (f : Reg n → ℝ) (s : ℝ) : 0 ≤ mass f s :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Residual computed before any change of basis, retaining the time parameter. -/
theorem mass_eq (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    let v := trialVector n s
    let r := field f s *ᵥ v - ((n:ℝ) * lam0 s) • v
    r ⬝ᵥ r = s^2 * mass f s := by
  dsimp only
  rw [dotProduct, mass, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [residual f hs x]; ring

/-- A strictly better terminal solution gives a true midpoint and a physical
gap bound at that same point. The minimum on the left is attained. -/
theorem boundary [NeZero n] {x y : Reg n} (hx : f x = 0) (hxy : f y < f x) :
    ∃ s ∈ Ioo (0:ℝ) 1, bottom f s + upper f s = 2 * (n * lam0 s) ∧
      minimumGap f ≤ Levels.separation (hermitian f s) ∧
      Levels.separation (hermitian f s) ≤ 2*s*Real.sqrt (mass f s) := by
  obtain ⟨s,hs,he⟩ := interior hx hxy
  have hc : s ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hs
  obtain ⟨_,_,_,hg⟩ := attains f
  refine ⟨s,hs,he,hg s hc,?_⟩
  rw [separation, mul_assoc]
  have hp : 0 ≤ s*Real.sqrt (mass f s) := mul_nonneg hs.1.le (Real.sqrt_nonneg _)
  apply midpoint (field_hermitian f s) _ (trial_unit n hc) he hp
  rw [mul_pow, Real.sq_sqrt (mass_nonneg _ _)]
  exact (mass_eq f hc).le

/-- A uniform weighted error bound gives a minimum-gap estimate for arbitrary signed costs. -/
theorem small [NeZero n] {x y : Reg n} (hx : f x = 0) (hxy : f y < f x)
    (h : ∀ s ∈ Icc (0:ℝ) 1, Real.sqrt (mass f s) ≤ d) :
    minimumGap f ≤ 2*d := by
  obtain ⟨s,hs,_,hm,hg⟩ := boundary hx hxy
  have hp := mul_le_of_le_one_left (Real.sqrt_nonneg (mass f s)) hs.2.le
  rw [mul_assoc] at hg
  exact hm.trans (hg.trans (mul_le_mul_of_nonneg_left
    (hp.trans (h _ (Ioo_subset_Icc_self hs))) (by norm_num)))

end Crossing

end Qatlib.Papers.AdiabPower02.MainResults.Physical
