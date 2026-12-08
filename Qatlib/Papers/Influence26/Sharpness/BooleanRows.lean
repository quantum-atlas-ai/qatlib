/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Chain
public import Qatlib.Papers.Influence26.InfluenceBound.Bridge.PaperInequalities
public import Qatlib.Papers.Influence26.InfluenceBound.Bridge.PaperTheorems
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
# The Boolean case of the variance-squared question

[Turturean2026], §9.5. For uniform Boolean responses the variance equals p(1−p);
the two-sided row theorem supplies a stronger variance-linear lower bound under a
uniform certificate budget. The statement for arbitrary real responses is open.
-/
@[expose] public section

namespace Qatlib.Papers.Influence26.Sharpness
open scoped BigOperators
open InfluenceBound (IsRow infl inflR flipSet mean)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Interpret a Boolean output in the original [0,1] scale. -/
noncomputable def binaryValue (g : InfluenceBound.Cube ι → Bool) (x : InfluenceBound.Cube ι) : ℝ :=
  if g x = true then 1 else 0

/-- Probability of one output value under the uniform input law. -/
noncomputable def outputMass (g : InfluenceBound.Cube ι → Bool) (b : Bool) : ℝ :=
  mean (fun x => if g x = b then 1 else 0)

private theorem mass_nonneg (g : InfluenceBound.Cube ι → Bool) (b : Bool) : 0 ≤ outputMass g b := by
  unfold outputMass mean
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg (fun x _ => by split <;> norm_num)

private theorem mass_add (g : InfluenceBound.Cube ι → Bool) :
    outputMass g true + outputMass g false = 1 := by
  have hx (x) : (if g x = true then (1:ℝ) else 0) + (if g x = false then 1 else 0) = 1 := by
    cases g x <;> norm_num
  simp only [outputMass, mean, ← add_div, ← Finset.sum_add_distrib, hx, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, InfluenceBound.Bridge.card_cube]
  exact div_self (by positivity)

/-- Under uniform inputs the variance of a Boolean indicator is the product of its two masses. -/
theorem binary_variance (g : InfluenceBound.Cube ι → Bool) :
    InfluenceBound.variance (binaryValue g) = outputMass g true * outputMass g false := by
  classical
  let p := outputMass g true
  have hx (x) : (binaryValue g x - p)^2 =
      (if g x = true then (1:ℝ) else 0)*(1-p)^2 +
      (if g x = false then (1:ℝ) else 0)*p^2 := by
    cases h : g x <;> simp [binaryValue,h]
  calc
    _ = outputMass g true*(1-p)^2 + outputMass g false*p^2 := by
      change (∑ x, (binaryValue g x - p)^2) / 2^Fintype.card ι = _
      simp_rw [hx]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      unfold outputMass mean
      ring
    _ = _ := by
      have hq : outputMass g false = 1-p := by dsimp [p]; linarith [mass_add g]
      rw [hq]
      change p*(1-p)^2 + (1-p)*p^2 = p*(1-p)
      ring

/-- Boolean flip probability is four times the half-difference influence of its indicator. -/
theorem binary_influence (g : InfluenceBound.Cube ι → Bool) (j : ι) :
    inflR (binaryValue g) j = infl g j / 4 := by
  classical
  have h (x) : ((binaryValue g x - binaryValue g (flipSet x {j}))/2)^2 =
      (if g (flipSet x {j}) ≠ g x then (1:ℝ) else 0) / 4 := by
    cases hx : g x <;> cases hy : g (flipSet x {j}) <;> norm_num [binaryValue,hx,hy]
  unfold inflR
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_boole]
  unfold infl
  ring

/-- Uniformly bounded Boolean rows give the variance-linear and variance-squared lower bounds
for one and the same coordinate, with the half-difference convention. -/
theorem boolean_row_influence [Nonempty ι] (g : InfluenceBound.Cube ι → Bool)
    (hnc : ∃ x y, g x ≠ g y) (lam : InfluenceBound.Cube ι → ι → ℝ) {K : ℝ}
    (hrow : ∀ x, IsRow g x (lam x)) (hcost : ∀ x, ∑ j, lam x j ≤ K) :
    ∃ j, InfluenceBound.variance (binaryValue g) / K^2 ≤ inflR (binaryValue g) j ∧
      4 * InfluenceBound.variance (binaryValue g)^2 / K^2 ≤ inflR (binaryValue g) j := by
  classical
  obtain ⟨u,v,huv⟩ := hnc
  have hpos (x : InfluenceBound.Cube ι) : 0 < ∑ j, lam x j := by
    have hopp : ∃ y, g y ≠ g x := by
      by_cases h : g u = g x
      · exact ⟨v, by simpa [← h] using huv.symm⟩
      · exact ⟨u,h⟩
    obtain ⟨y,hy⟩ := hopp
    exact lt_of_lt_of_le zero_lt_one (InfluenceBound.Bridge.row_norm_ge_one hy (hrow x))
  have hK : 0 < K := (hpos u).trans_le (hcost u)
  let w := fun b : Bool =>
    (∑ x : InfluenceBound.Cube ι, if g x = b then 1 / (∑ j, lam x j) else 0) / 2 ^ Fintype.card ι
  have hm (b : Bool) : outputMass g b / K ≤ w b := by
    unfold outputMass mean
    dsimp [w]
    rw [div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro x _
    by_cases he : g x = b
    · simpa [he] using one_div_le_one_div_of_le (hpos x) (hcost x)
    · simp [he]
  have ht := (InfluenceBound.Bridge.twoSided_iff_printed.mp InfluenceBound.twoSidedInequality)
    ι g ⟨u,v,huv⟩ lam hrow
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => infl g j)
  rw [hj] at ht
  change 4*w true*w false ≤ infl g j at ht
  have hp : 0 ≤ outputMass g true / K := div_nonneg (mass_nonneg _ _) hK.le
  have hq : 0 ≤ outputMass g false / K := div_nonneg (mass_nonneg _ _) hK.le
  have hprod := mul_le_mul (hm true) (hm false) hq (hp.trans (hm true))
  have hlin : outputMass g true * outputMass g false / K^2 ≤ infl g j / 4 := by
    calc
      _ = (outputMass g true / K) * (outputMass g false / K) := by ring
      _ ≤ w true * w false := hprod
      _ ≤ _ := by linarith
  have hV : 4 * (outputMass g true * outputMass g false)^2 ≤
      outputMass g true * outputMass g false := by
    have hquarter : 4 * (outputMass g true * outputMass g false) ≤ 1 := by
      have hsum := congrArg (fun a : ℝ => a^2) (mass_add g)
      change (outputMass g true + outputMass g false)^2 = (1:ℝ)^2 at hsum
      nlinarith [sq_nonneg (outputMass g true - outputMass g false)]
    have hnon : 0 ≤ outputMass g true * outputMass g false :=
      mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)
    nlinarith [mul_le_mul_of_nonneg_right hquarter hnon]
  refine ⟨j, ?_, ?_⟩
  · simpa [binary_variance, binary_influence] using hlin
  · rw [binary_variance, binary_influence]
    exact (div_le_div_of_nonneg_right hV (sq_nonneg K)).trans hlin

end Qatlib.Papers.Influence26.Sharpness
