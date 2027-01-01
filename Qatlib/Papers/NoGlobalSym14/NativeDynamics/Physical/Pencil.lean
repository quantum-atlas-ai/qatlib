/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Centering
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact pencil for the small physical eigenvalues

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

open ScalarModels
variable {δ a g u s q : ℝ}

/-- The energy variable is x=δs, with δ=1/√n. The constant term of the
scaled cubic is kept exact. -/
def cubic (δ a g u s : ℝ) := (1+a)*(1+δ*s) - s^2*(1+u-δ*s*g)

/-- Uniform error relative to the limiting quadratic in the search
window. This polynomial estimate is independent of the lower cutoff. -/
theorem remainder (hd : 0 < δ) (hd' : δ ≤ 1/256) (ha : 0 < a) (ha' : a ≤ δ)
    (hg : 0 ≤ g) (hg' : g ≤ 2) (hu : 0 ≤ u) (hu' : u ≤ 8*δ) (hs : |s| ≤ 2) :
    |cubic δ a g u s - (1-s^2)| ≤ 56*δ := by
  have he : cubic δ a g u s - (1-s^2) =
      (a+(1+a)*δ*s) + (-(s^2*u)+s^3*δ*g) := by rw [cubic];ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_
  simp only [abs_mul,abs_neg,abs_pow,abs_of_pos hd,abs_of_pos ha,abs_of_nonneg hg,
    abs_of_nonneg hu,abs_of_pos (by positivity : 0 < 1+a)]
  have h₁ : 1+a ≤ 2 := by linarith
  calc
    _ ≤ δ + 2*δ*2 + (2^2*(8*δ)+2^3*δ*2) := by gcongr
    _ ≤ _ := by linarith

/-- A root for either choice of sign, within the interval of magnitudes
between one half and two. -/
theorem bracket (hd : 0 < δ) (hd' : δ ≤ 1/256) (ha : 0 < a) (ha' : a ≤ δ)
    (hg : 0 ≤ g) (hg' : g ≤ 2) (hu : 0 ≤ u) (hu' : u ≤ 8*δ)
    (hq : |q| = 1) :
    ∃ s, cubic δ a g u s = 0 ∧ 1/2 < |s| ∧ |s| < 2 ∧ |s-q| ≤ 56*δ := by
  let p := fun x => cubic δ a g u (q*x)
  have hc : Continuous p := by unfold p cubic;fun_prop
  have bound (x : ℝ) (hx : 0 ≤ x) (hu₀ : x ≤ 2) :
      |p x - (1-x^2)| ≤ 56*δ := by
    have hv : |q*x| = x := by rw [abs_mul,hq,one_mul,abs_of_nonneg hx]
    rw [show x^2 = (q*x)^2 by rw [← sq_abs (q*x),hv]]
    exact remainder hd hd' ha ha' hg hg' hu hu' (hv.le.trans hu₀)
  have h₀ : 0 < p (1/2) := by
    linarith only [hd',(abs_le.mp (bound (1/2) (by norm_num) (by norm_num))).1]
  have h₁ : p 2 < 0 := by
    linarith only [hd',(abs_le.mp (bound 2 (by norm_num) le_rfl)).2]
  obtain ⟨x,⟨hx,hx'⟩,he⟩ := intermediate_value_Ioo' (by norm_num : (1/2:ℝ) ≤ 2)
    hc.continuousOn (show (0:ℝ) ∈ Ioo (p 2) (p (1/2)) from ⟨h₁,h₀⟩)
  have hp : 0 ≤ x := by linarith
  have ht := bound x hp hx'.le
  rw [he,zero_sub,abs_neg,abs_sub_comm,show x^2-1 = (x-1)*(x+1) by ring,abs_mul,
    abs_of_pos (by linarith : 0 < x+1)] at ht
  refine ⟨q*x,he,?_,?_,?_⟩
  · rwa [abs_mul,hq,one_mul,abs_of_nonneg hp]
  · rwa [abs_mul,hq,one_mul,abs_of_nonneg hp]
  rw [show q*x-q = q*(x-1) by ring,abs_mul,hq,one_mul]
  exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith : 1 ≤ x+1)).trans ht

end Spectrum

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
