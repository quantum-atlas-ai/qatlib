/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.Influence26.Sharpness.StoppingInfluence
public import Qatlib.Papers.Influence26.Sharpness.BooleanRows
public import Qatlib.Papers.Influence26.Sharpness.CertificateDepth
import Mathlib.Tactic

/-!
# Bias and the expected-read influence bound for the stopping example

The exact two fiber probabilities and the expected number of reads determine the OSSS lower bound for this tree.
-/
@[expose] public section
namespace Qatlib.Papers.Influence26.Sharpness
open Qatlib.Papers.Influence26 (Cube card_cube uniformMean)
open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs (run)
open Qatlib.Concepts.QueryComplexity.DegreeMethod (IsCertificateFor deterministicQueryComplexity)
open scoped BigOperators
noncomputable section

private theorem positive_condition (n : ℕ) (b : Bool) (z : Cube n) :
    stoppingAnswer n (Fin.cons b z) = true ↔ b=false ∨ z = fun _ => false := by
  change (run _ _).1 = true ↔ _
  rw [firstOrAllPositiveTree_accepts]
  simp only [Fin.cons_zero,Fin.cons_succ]
  constructor
  · rintro (e|h)
    · exact Or.inl e
    · exact Or.inr (funext h)
  · rintro (e|e)
    · exact Or.inl e
    · exact Or.inr (fun j => congrFun e j)

/-- The positive output has mass (1+2⁻ⁿ)/2 and the negative output has mass
(1−2⁻ⁿ)/2 on the n+1 bit cube. -/
theorem stopping_output_probabilities (n : ℕ) :
    outputMass (stoppingAnswer n) true = (1+(1/2:ℝ)^n)/2 ∧
    outputMass (stoppingAnswer n) false = (1-(1/2:ℝ)^n)/2 := by
  classical
  have count : (∑ x : Cube (n+1), if stoppingAnswer n x=true then (1:ℝ) else 0) =
      1+(2:ℝ)^n := by
    let F := fun x : Cube (n+1) => if stoppingAnswer n x=true then (1:ℝ) else 0
    have hs := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) F
    change (∑ x, F x) = _
    rw [← hs,Fintype.sum_prod_type,Fintype.sum_bool]
    change (∑ z : Cube n, if stoppingAnswer n (Fin.cons true z)=true then (1:ℝ) else 0) +
        (∑ z : Cube n, if stoppingAnswer n (Fin.cons false z)=true then (1:ℝ) else 0) = _
    simp [positive_condition]
  have pos : outputMass (stoppingAnswer n) true=(1+(1/2:ℝ)^n)/2 := by
    unfold outputMass InfluenceBound.mean
    rw [count,Fintype.card_fin]
    simp only [one_div, inv_pow, pow_succ]
    field_simp
    ring
  refine ⟨pos,?_⟩
  have total : outputMass (stoppingAnswer n) true + outputMass (stoppingAnswer n) false = 1 := by
    have point (x : Cube (n+1)) :
        (if stoppingAnswer n x=true then (1:ℝ) else 0) +
        (if stoppingAnswer n x=false then 1 else 0) = 1 := by
      cases stoppingAnswer n x <;> norm_num
    simp only [outputMass,InfluenceBound.mean, ← add_div, ← Finset.sum_add_distrib,point,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,card_cube,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_ofNat]
    exact div_self (by positivity)
  linarith only [total,pos]

/-- Dividing four times Boolean variance by the actual mean read count gives exactly
(1−4⁻ⁿ)/(2−2⁻ⁿ). The leading bit's influence attains or exceeds this estimate. -/
theorem stopping_expected_read_estimate {n : ℕ} (hn : 0 < n) :
    (4*outputMass (stoppingAnswer n) true*outputMass (stoppingAnswer n) false) /
      uniformMean (fun x : Cube (n+1) => ((run x (firstOrAllPositiveTree n)).2:ℝ)) =
        (1-(1/4:ℝ)^n)/(2-(1/2:ℝ)^n) ∧
      (1-(1/4:ℝ)^n)/(2-(1/2:ℝ)^n) ≤ InfluenceBound.infl (stoppingAnswer n) 0 := by
  let u := (1/2:ℝ)^n
  have eqfour : (1/4:ℝ)^n = u^2 := by
    dsimp [u]; rw [sq,←mul_pow]; norm_num
  obtain ⟨hp,hq⟩ := stopping_output_probabilities n
  rw [firstOrAllPositiveTree_expected_queries, hp,hq,stopping_first_influence,eqfour]
  change 4*((1+u)/2)*((1-u)/2)/(2-u)=(1-u^2)/(2-u) ∧
    (1-u^2)/(2-u) ≤ 1-u
  constructor
  · ring
  · have hu : u ≤ 1/2 := by
      simpa [u] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) ≤ 1) (show 1 ≤ n by omega)
    apply (div_le_iff₀ (by linarith)).2
    nlinarith [mul_nonneg (show 0 ≤ 1-u by linarith) (show 0 ≤ 1-2*u by linarith)]

/-- The worst-case-depth expression is at most the reciprocal of the suffix length,
despite the constant-order expected-read lower bound. -/
theorem stopping_worst_depth_estimate {n : ℕ} (hn : 0<n) :
    let g := stoppingAnswer n
    4*outputMass g true*outputMass g false /
      (Qatlib.Concepts.QueryComplexity.DegreeMethod.deterministicQueryComplexity g : ℝ) ≤ 1/(n:ℝ) := by
  classical
  let D := Qatlib.Concepts.QueryComplexity.DegreeMethod.deterministicQueryComplexity (stoppingAnswer n)
  have lower : (n:ℝ) ≤ D := by exact_mod_cast stopping_depth_lower_bound n
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨hp,hq⟩ := stopping_output_probabilities n
  change 4*outputMass (stoppingAnswer n) true * outputMass (stoppingAnswer n) false /
    (D:ℝ) ≤ 1/(n:ℝ)
  apply (div_le_div_of_nonneg_right _ (pos.trans_le lower).le).trans
    (one_div_le_one_div_of_le pos lower)
  rw [hp,hq]
  nlinarith [sq_nonneg ((1/2:ℝ)^n)]

/-- For any valid budgets on the two certificate fibers, the certificate lower-bound
expression for the stopping example is at most the reciprocal of its suffix length. -/
theorem stopping_worst_certificate_estimate {n : ℕ} (hn : 0 < n) (c₀ c₁ : ℕ)
    (zero_cert : ∀ x, stoppingAnswer n x = false →
      ∃ S, IsCertificateFor (stoppingAnswer n) x S ∧ S.card ≤ c₀)
    (one_cert : ∀ x, stoppingAnswer n x = true →
      ∃ S, IsCertificateFor (stoppingAnswer n) x S ∧ S.card ≤ c₁) :
    4 * outputMass (stoppingAnswer n) true * outputMass (stoppingAnswer n) false /
      ((c₀:ℝ) * c₁) ≤ 1/(n:ℝ) := by
  let D := deterministicQueryComplexity (stoppingAnswer n)
  have lower : n ≤ D := stopping_depth_lower_bound n
  have upper : D ≤ c₀*c₁ :=
    deterministic_depth_le_two_sided_certificates (stoppingAnswer n) c₀ c₁ zero_cert one_cert
  have mass_nonneg (b : Bool) : 0 ≤ outputMass (stoppingAnswer n) b := by
    unfold outputMass InfluenceBound.mean
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split <;> norm_num)) (by positivity)
  have Dpos : (0:ℝ) < D := by exact_mod_cast (hn.trans_le lower)
  have cap : (D:ℝ) ≤ (c₀:ℝ)*c₁ := by exact_mod_cast upper
  have pos := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mass_nonneg true)) (mass_nonneg false)
  exact (div_le_div_of_nonneg_left pos Dpos cap).trans (stopping_worst_depth_estimate hn)

end
end Qatlib.Papers.Influence26.Sharpness
