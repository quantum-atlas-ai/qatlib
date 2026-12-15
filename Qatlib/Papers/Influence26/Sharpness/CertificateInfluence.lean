/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.Influence26.Sharpness.BooleanRows
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.SensitivityDefinitions
import Mathlib.Tactic

/-!
# Boolean flip influence from separate certificate bounds on the two fibers

Separate size bounds on certificates in the two Boolean fibers give a lower bound on maximum uniform flip influence.
-/
@[expose] public section
namespace Qatlib.Papers.Influence26.Sharpness
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open InfluenceBound (IsRow infl mean flipSet)
open scoped BigOperators
noncomputable section

/-- The indicator weights of an exact certificate are a fractional certificate row. -/
theorem certificate_indicator_row {n : ℕ} {f : InfluenceBound.Cube (Fin n) → Bool} {x : InfluenceBound.Cube (Fin n)}
    {S : Finset (Fin n)} (cert : IsCertificateFor f x S) :
    IsRow f x (fun j => if j ∈ S then (1:ℝ) else 0) := by
  classical
  constructor
  · intro j
    by_cases h : j ∈ S <;> simp [h]
  · intro B hB
    have hit : ∃ j ∈ B, j ∈ S := by
      by_contra! h
      apply hB
      apply cert
      intro j hj
      have out : j ∉ B := fun hB' => h j hB' hj
      simp [flipSet,out]
    obtain ⟨j,hj,hS⟩ := hit
    have z := Finset.single_le_sum (f := fun k => if k ∈ S then (1:ℝ) else 0)
      (fun k _ => by split <;> norm_num) hj
    simpa [hS] using z

/-- A uniform nonconstant Boolean function with exact certificates of size at most
C(b) on output b has a coordinate of flip influence at least
4 Pr[1] Pr[0] / (C(1) C(0)), as in [Turturean2026], Eq. (9.1). -/
theorem influence_lower_bound_of_two_sided_certificates {n : ℕ} [Nonempty (Fin n)]
    (f : InfluenceBound.Cube (Fin n) → Bool) (nonconstant : ∃ x y, f x ≠ f y) (C : Bool → ℕ)
    (certs : ∀ x, ∃ S, IsCertificateFor f x S ∧ S.card ≤ C (f x)) :
    ∃ j, 4 * outputMass f true * outputMass f false /
      ((C true : ℝ) * (C false : ℝ)) ≤ infl f j := by
  classical
  choose S valid cost using certs
  let rowIndicator := fun (x : InfluenceBound.Cube (Fin n)) (j : Fin n) => if j ∈ S x then (1:ℝ) else 0
  have hr (x) : IsRow f x (rowIndicator x) := certificate_indicator_row (valid x)
  have hcard (x) : (∑ j, rowIndicator x j) = ((S x).card:ℝ) := by
    simp only [rowIndicator, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hpos (x) : 0 < ∑ j, rowIndicator x j := by
    obtain ⟨u,v,huv⟩ := nonconstant
    obtain ⟨y,hy⟩ : ∃ y, f y ≠ f x := by
      by_cases h : f u = f x
      · exact ⟨v, by simpa [← h] using huv.symm⟩
      · exact ⟨u,h⟩
    exact lt_of_lt_of_le zero_lt_one (InfluenceBound.Bridge.row_norm_ge_one hy (hr x))
  let w := fun b : Bool =>
    (∑ x, if f x = b then 1 / (∑ j, rowIndicator x j) else 0) / 2^n
  have hm (b : Bool) : outputMass f b / (C b : ℝ) ≤ w b := by
    unfold outputMass mean
    dsimp only [w]
    rw [Fintype.card_fin, div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro x _
    by_cases e : f x = b
    · have hc : (∑ j, rowIndicator x j) ≤ (C b:ℝ) := by rw [hcard, ← e]; exact_mod_cast cost x
      simpa [e] using one_div_le_one_div_of_le (hpos x) hc
    · simp [e]
  have mpos (b : Bool) : 0 ≤ outputMass f b / (C b:ℝ) := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    unfold outputMass mean
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun x _ => by split <;> norm_num)
  have ht := (InfluenceBound.Bridge.twoSided_iff_printed.mp InfluenceBound.twoSidedInequality)
    (Fin n) f nonconstant rowIndicator hr
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => infl f j)
  rw [hj,Fintype.card_fin] at ht
  change 4*w true*w false ≤ infl f j at ht
  have hh := mul_le_mul (hm true) (hm false) (mpos false) ((mpos true).trans (hm true))
  refine ⟨j, ?_⟩
  calc
    _ = 4*((outputMass f true/(C true:ℝ))*(outputMass f false/(C false:ℝ))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ 4*(w true*w false) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ ≤ _ := by linarith only [ht]
end
end Qatlib.Papers.Influence26.Sharpness
