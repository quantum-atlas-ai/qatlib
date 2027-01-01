/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.EdgeTally
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The weighted path estimate and the exact pairwise variance

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Canonical

open SimpleGraph

/-- Weighted Cauchy–Schwarz with one more positive edge weight. -/
theorem weighted (a b w r v : ℝ) (hw : 0 < w) (hr : 0 ≤ r)
    (hv : 0 ≤ v) (hh : b^2 ≤ r*v) :
    (a+b)^2 ≤ (w⁻¹+r)*(w*a^2+v) := by
  have hm : 2*a*b ≤ r*w*a^2+w⁻¹*v := by
    rcases hr.eq_or_lt with e|e
    · subst r
      have hb : b = 0 := by nlinarith
      rw [hb,mul_zero,zero_mul,zero_mul,zero_add]
      exact mul_nonneg (inv_nonneg.mpr hw.le) hv
    apply le_of_mul_le_mul_left _ (mul_pos e hw)
    rw [mul_add,← mul_assoc _ w⁻¹,mul_assoc r w w⁻¹,mul_inv_cancel₀ hw.ne']
    nlinarith [sq_nonneg (r*w*a-b)]
  rw [add_mul,mul_add,← mul_assoc w⁻¹,inv_mul_cancel₀ hw.ne']
  linarith

/-- On a trail the contribution of each edge in either direction is used only once. -/
theorem cauchy (hp : ∀ i, 0 < ψ i) (f : V → ℝ) (p : G.Walk x y) (ht : p.IsTrail) :
    (f x-f y)^2 ≤ resistance ψ p * heat ψ f p := by
  induction p with
  | nil => simp [resistance,tally_nil]
  | @cons x z y h p ih =>
    have hp' := ((Walk.isTrail_cons h p).mp ht).1
    rw [resistance_step h p ht,heat_step h p ht,
      show f x-f y = (f x-f z)+(f z-f y) by ring]
    exact weighted _ _ _ _ _ (mul_pos (hp x) (hp z)) (resistance_nonneg hp p)
      (tally_nonneg p (fun e => edge_nonneg hp f e.1 e.2)) (ih hp')

omit [DecidableEq V] in
/-- Weighted mean zero and unit total probability give the ordered-pair identity. -/
theorem variance (hn : ∑ i, ψ i^2 = 1) (hf : ∑ i, ψ i^2*f i = 0) :
    (∑ a : V × V, ψ a.1^2*ψ a.2^2*(f a.1-f a.2)^2) = 2*((ψ*f) ⬝ᵥ (ψ*f)) := by
  let M := ∑ i, ψ i^2*f i^2
  have h (i : V) : (∑ j, ψ i^2*ψ j^2*(f i-f j)^2) = ψ i^2*f i^2+ψ i^2*M := by
    have he (j : V) : ψ i^2*ψ j^2*(f i-f j)^2 =
        ψ i^2*f i^2*ψ j^2 + ψ i^2*(ψ j^2*f j^2) - (2*ψ i^2*f i)*(ψ j^2*f j) := by ring
    simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,hn,hf,mul_zero,mul_one,sub_zero]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [h,Finset.sum_add_distrib,← Finset.sum_mul,hn,one_mul]
  have he : (ψ*f) ⬝ᵥ (ψ*f) = M := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.mul_apply,← sq,mul_pow]
  rw [he,two_mul]

omit [DecidableEq V] in
/-- In spectral coordinates a perpendicular test is centered after division by ψ. -/
theorem test_variance (hp : ∀ i, 0 < ψ i) (hn : ∑ i, ψ i^2 = 1) (hu : u ⬝ᵥ ψ = 0) :
    (∑ a : V × V, ψ a.1^2*ψ a.2^2*((u/ψ) a.1-(u/ψ) a.2)^2) = 2*(u ⬝ᵥ u) := by
  have hmean : ∑ i, ψ i^2*(u/ψ) i = 0 := by
    have hi (i : V) : ψ i^2*(u/ψ) i = u i*ψ i := by
      rw [sq,mul_assoc]
      have h : ψ i*(u/ψ) i = u i := congrFun (reweight hp u) i
      rw [h,mul_comm]
    simp only [hi]
    exact hu
  rw [variance hn hmean,reweight hp]

end Canonical

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
