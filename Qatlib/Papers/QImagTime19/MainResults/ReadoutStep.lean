/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.BackwardTest
public import Qatlib.Papers.QImagTime19.MainResults.LatticeKernel

@[expose] public section

/-!
# Error of a single QITE update seen from a specified readout

A nearby update uses the vector guarantee of Equation (32) on the
ideal input. For a distant update, the gate commutes with the test
and the normalized imaginary-time filter has exponentially small
effect on it. Combining the estimates gives a common summable weight
on pairs of physical sites.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ReadoutStep

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LatticeSupport
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep
open Qatlib.Papers.QImagTime19.MainResults.BackwardTest
open Qatlib.Papers.QImagTime19.MainResults.LatticeKernel

variable {N d : ℕ} {p : Fin N ↪ (Fin d → ℤ)} {S R : Finset (Fin N)}
    {ψ : State (Bits N)} {C τ v : ℝ} {H A U : Matrix (Bits N) (Bits N) ℂ}

/-- A factor common to all site pairs in the bound. -/
def factor (C v : ℝ) : ℝ := 8 * Real.exp (-v / (4 * C))

theorem factor_pos (C v : ℝ) : 0 < factor C v := by unfold factor; positivity

private theorem near {r : ℕ} (hC : 0 < C) (h : (r : ℝ) ≤ v) :
    2 * (2 * Real.sqrt 2 * Real.exp (-v / (2 * C))) ≤ factor C v * kernel C r := by
  have hs : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [factor, kernel, mul_assoc (8 : ℝ), ← Real.exp_add (-v / (4 * C)), ← mul_assoc (2 : ℝ)]
  refine mul_le_mul (by linarith) ?_ (Real.exp_pos _).le (by norm_num)
  rw [Real.exp_le_exp]
  calc
    _ = -v / (4 * C) + -v / (4 * C) := by ring
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right (neg_le_neg h) (by positivity)) _

private theorem far {r : ℕ} (hC : 0 < C) (h : v ≤ (r : ℝ)) (he : Real.exp 2 ≤ 8) :
    Real.exp 2 * Real.exp (-(r : ℝ) / C) ≤ factor C v * kernel C r := by
  rw [factor, kernel, mul_assoc (8 : ℝ), ← Real.exp_add (-v / (4 * C))]
  refine mul_le_mul he ?_ (Real.exp_pos _).le (by norm_num)
  rw [Real.exp_le_exp, ← add_div, show -(r : ℝ) / C = (-4 * r) / (4 * C) by ring]
  exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    (by positivity)

/-- When the readout is disjoint from the gate, the single-step
error is controlled directly by Equation (24) on the ideal input. -/
theorem remote (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ)
    (hs : Supported S H) (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1 / 2) (hv : 0 ≤ v)
    (hu : LocalUnitary (splitSites (neighborhood p S v)) U)
    (ha : Supported R A) (hh : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {w : ℝ} (hw : v < w) (hg : ∀ i ∈ S, ∀ j ∈ R, w ≤ (manhattan (p j) (p i) : ℝ)) :
    ‖inner ℂ (imaginaryStep H τ ψ) (act A (imaginaryStep H τ ψ)) -
      inner ℂ (act U ψ) (act A (act U ψ))‖ ≤ Real.exp 2 * Real.exp (-w / C) := by
  have hd : Disjoint R (neighborhood p S v) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i,hi,he⟩ := mem_neighborhood.mp hj'
    exact hw.not_ge ((hg i hi j hj).trans he)
  have hst : S ⊆ Rᶜ := fun i hi => Finset.mem_compl.mpr fun he =>
    Finset.disjoint_left.mp hd he (subset_neighborhood p S hv hi)
  have hgap : Gap p S Rᶜ w := fun i hi j hj => hg i hi j (by simpa using hj)
  rw [pull, unchanged hd ha hu]
  obtain ⟨B,rfl⟩ := as_exterior (show Disjoint R Rᶜ from disjoint_compl_right) ha
  have ho := outside_test hψ hc hs hH ht hst (hv.trans hw.le) hgap B hh hn
  rw [Matrix.mul_sub, Matrix.trace_sub, FilterIdentity.test, FilterIdentity.test] at ho
  exact ho

/-- There is a pair consisting of an original term site and a readout
site that pays for the error. In particular, a distant operation cannot
contribute one full vector-error allowance at every other site. -/
theorem pair (hC : 0 < C) (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ)
    (hs : Supported S H) (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1 / 2) (hv : 0 ≤ v)
    (hu : LocalUnitary (splitSites (neighborhood p S v)) U)
    (he : ‖imaginaryStep H τ ψ - act U ψ‖ ≤ 2 * Real.sqrt 2 * Real.exp (-v / (2 * C)))
    (ha : Supported R A) (hh : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    (hS : S.Nonempty) (hR : R.Nonempty) :
    ∃ i ∈ S, ∃ j ∈ R, ‖inner ℂ (imaginaryStep H τ ψ) (act A (imaginaryStep H τ ψ)) -
      inner ℂ (act U ψ) (act A (act U ψ))‖ ≤
        factor C v * kernel C (manhattan (p j) (p i)) := by
  obtain ⟨⟨i,j⟩,hij,hmin⟩ := Finset.exists_min_image (S ×ˢ R)
    (fun a => manhattan (p a.2) (p a.1)) (hS.product hR)
  refine ⟨i,(Finset.mem_product.mp hij).1,j,(Finset.mem_product.mp hij).2,?_⟩
  rcases le_or_gt (manhattan (p j) (p i) : ℝ) v with h | h
  · have hU : U ∈ Matrix.unitaryGroup (Bits N) ℂ := by
      obtain ⟨V,hV,rfl⟩ := hu
      exact lift_unitary _ hV
    refine (MarginalControl.expectation (norm_imaginaryStep_eq_one hψ)
      ((norm_act_unitary hU ψ).trans hψ) hn).trans ?_
    exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans (near hC h)
  · have hexp : Real.exp 2 ≤ 8 :=
      le_of_mul_le_mul_right (FilterScale.penalty hH ht hψ).2.le (FilterScale.weight_pos H τ hψ)
    refine le_trans ?_ (far hC h.le hexp)
    apply remote hψ hc hs hH ht hv hu ha hh hn h
    intro a ha b hb
    exact_mod_cast hmin (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩)

end Qatlib.Papers.QImagTime19.MainResults.ReadoutStep
