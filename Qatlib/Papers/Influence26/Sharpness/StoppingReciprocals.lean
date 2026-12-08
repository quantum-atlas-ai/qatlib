/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.Influence26.Sharpness.StoppingBounds
public import Qatlib.Papers.Influence26.Sharpness.CertificateInfluence
import Mathlib.Tactic

/-!
# Average reciprocal certificate costs for the stopping example

One positive leading bit certifies acceptance, while two negative signs suffice to certify rejection.
-/
@[expose] public section
namespace Qatlib.Papers.Influence26.Sharpness
open Qatlib.Papers.Influence26 (Cube card_cube uniformMean)
open Qatlib.Concepts.QueryComplexity.DegreeMethod (IsCertificateFor)
open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs (run)
open scoped BigOperators
noncomputable section

private theorem yes (n : ℕ) (x : Cube (n+1)) :
    stoppingAnswer n x = true ↔ x 0=false ∨ ∀ j : Fin n, x j.succ=false :=
  firstOrAllPositiveTree_accepts n x

/-- A positive leading sign costs one coordinate to certify. Any negative output is
certified by the leading negative sign and one negative suffix sign. -/
theorem stopping_certificates_by_input (n : ℕ) (x : Cube (n+1)) :
    ∃ S, IsCertificateFor (stoppingAnswer n) x S ∧
      (x 0=false → S.card=1) ∧ (stoppingAnswer n x=false → S.card=2) := by
  classical
  cases head : x 0 with
  | false =>
    have hx := (yes n x).2 (Or.inl head)
    refine ⟨{0}, ?_, fun _ => by simp, fun h => by simp [hx] at h⟩
    intro y hy
    have hy0 := (hy 0 (by simp)).trans head
    exact ((yes n y).2 (Or.inl hy0)).trans hx.symm
  | true =>
    cases value : stoppingAnswer n x with
    | false =>
      have exists_neg : ∃ j : Fin n, x j.succ=true := by
        by_contra! none
        have htail (j : Fin n) : x j.succ=false := by cases e : x j.succ <;> simp_all
        have h := (yes n x).2 (Or.inr htail)
        simp [value] at h
      obtain ⟨j,hj⟩ := exists_neg
      refine ⟨{0,j.succ}, ?_, fun h => by simp at h, fun _ => by
        simp [Ne.symm (Fin.succ_ne_zero j)]⟩
      intro y hy
      have hyhead : y 0=true := (hy 0 (by simp)).trans head
      have hyneg : y j.succ=true := (hy j.succ (by simp)).trans hj
      cases ey : stoppingAnswer n y with
      | false => exact value.symm
      | true =>
        rcases (yes n y).1 ey with bad | tail
        · simp [hyhead] at bad
        · have contra := tail j; simp [hyneg] at contra
    | true =>
      refine ⟨Finset.univ,?_,fun h => by simp at h,fun h => by simp at h⟩
      intro y hy
      exact congrArg _ (funext (fun i => hy i (Finset.mem_univ i)))

private theorem half_leading_positive (n : ℕ) :
    uniformMean (fun x : Cube (n+1) => if x 0=false then (1:ℝ) else 0) = 1/2 := by
  classical
  let H := fun x : Cube (n+1) => if x 0=false then (1:ℝ) else 0
  have hs := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) H
  have hsum : (∑ x, H x)=(2:ℝ)^n := by
    rw [← hs,Fintype.sum_prod_type,Fintype.sum_bool]
    change (∑ z : Cube n, H (Fin.cons true z)) + (∑ z : Cube n, H (Fin.cons false z)) = _
    simp [H]
  change (∑ x, H x)/(Fintype.card (Cube (n+1)):ℝ) = _
  rw [hsum,card_cube]
  push_cast
  rw [pow_succ]
  field_simp

/-- The stopping example admits rows whose two-sided reciprocal-cost expression is at least
its negative output mass, i.e. 1/2−2⁻⁽ⁿ⁺¹⁾, even though one positive input needs n suffix bits. -/
theorem stopping_reciprocal_row_estimate (n : ℕ) :
    ∃ lam : Cube (n+1) → Fin (n+1) → ℝ,
      (∀ x, InfluenceBound.IsRow (stoppingAnswer n) x (lam x)) ∧
      1/2 - (1/2:ℝ)^(n+1) ≤ 4 *
        uniformMean (fun x => if stoppingAnswer n x=true then 1/(∑ j, lam x j) else 0) *
        uniformMean (fun x => if stoppingAnswer n x=false then 1/(∑ j, lam x j) else 0) := by
  classical
  choose S valid head neg using stopping_certificates_by_input n
  let lam := fun (x : Cube (n+1)) (j : Fin (n+1)) => if j ∈ S x then (1:ℝ) else 0
  refine ⟨lam,fun x => certificate_indicator_row (valid x),?_⟩
  have size (x) : (∑ j, lam x j) = ((S x).card:ℝ) := by simp [lam]
  let H := fun x : Cube (n+1) => if x 0=false then (1:ℝ) else 0
  let P := fun x : Cube (n+1) => if stoppingAnswer n x=true then 1/(∑ j,lam x j) else 0
  let N := fun x : Cube (n+1) => if stoppingAnswer n x=false then 1/(∑ j,lam x j) else 0
  have each (x : Cube (n+1)) : H x ≤ P x := by
    dsimp [H,P]
    rw [size]
    cases hx : x 0 with
    | false => simp [(yes n x).2 (Or.inl hx),head x hx]
    | true => cases out : stoppingAnswer n x <;> simp
  have lower : 1/2 ≤ uniformMean P := by
    rw [← half_leading_positive n]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => each x)) (by positivity)
  have neg_eq (x) : N x = (if stoppingAnswer n x=false then (1:ℝ) else 0)/2 := by
    dsimp [N]; rw [size]
    cases h : stoppingAnswer n x with
    | false => simp [neg x h]
    | true => simp
  have neg_mean : uniformMean N = outputMass (stoppingAnswer n) false/2 := by
    simp only [uniformMean,neg_eq,←Finset.sum_div,outputMass,InfluenceBound.mean,
      card_cube,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    ring
  change _ ≤ 4*uniformMean P*uniformMean N
  rw [neg_mean,(stopping_output_probabilities n).2,pow_succ]
  have ub : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn : 0 ≤ (1-(1/2:ℝ)^n)/2/2 := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right lower hn]

end
end Qatlib.Papers.Influence26.Sharpness
