/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfacesDefs
public import Qatlib.Papers.NonlinBool08.MainResults.BentCore.Basic
import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfaces
import Qatlib.Papers.NonlinBool08.MainResults.MaioranaMcFarland.Lemma4
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Noisy Bell character estimation

[PauliBounds23], Appendix S5, Eqs. (S120)–(S122)
([arXiv:2309.13461v3](https://arxiv.org/abs/2309.13461v3)).
The character uses dual binary coordinates, with the two halves of a
symplectic frequency interchanged. The noisy Bell law is the inverse Walsh
transform of the attenuated coefficients. Inverting the attenuation yields an
unbiased bounded score and an independent-sample error bound.
-/

@[expose] public section

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Papers.NonlinBool08.MainResults.BentCore
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

namespace Qatlib.Papers.PauliBounds23.LearningBounds

/-- The real Walsh character in dual binary coordinates. -/
noncomputable def bellCharacter {m : ℕ} (b a : BVec m) : ℝ := eps (dot b a)

/-- The tensor-product depolarizing attenuation of a weight-`w` Pauli
whose two Bell registers each experience the single-qubit noise. -/
noncomputable def attenuation (p : ℝ) (w : ℕ) : ℝ := (1 - p) ^ (2 * w)

/-- The noisy outcome weights in Eq. (S120), expressed in dual coordinates. -/
noncomputable def noisyBellMass {m : ℕ} (p : ℝ) (weight : BVec m → ℕ)
    (eigenvalues : BVec m → ℝ) (a : BVec m) : ℝ :=
  (∑ b, bellCharacter b a * (attenuation p (weight b) * eigenvalues b)) / (2 : ℝ) ^ m

/-- The inverse attenuation applied to the sampled character in Eq. (S121). -/
noncomputable def correctedScore {m : ℕ} (p : ℝ) (w : ℕ) (b a : BVec m) : ℝ :=
  bellCharacter b a / attenuation p w

/-- Distinct Walsh characters have zero inner product, and the squared
norm of every character is the size of the outcome space. -/
theorem sum_bell_character_mul {m : ℕ} (b c : BVec m) :
    (∑ a, bellCharacter b a * bellCharacter c a) =
      if b = c then (2 : ℝ) ^ m else 0 := by
  have hf (a : BVec m) : bellCharacter b a * bellCharacter c a =
      (eps (dot (b + c) a) : ℝ) := by
    unfold bellCharacter
    rw [← Int.cast_mul, ← eps_add]
    change (eps (dotProduct b a + dotProduct c a) : ℝ) = eps (dotProduct (b + c) a)
    rw [add_dotProduct]
  have he : b + c = 0 ↔ b = c := by
    constructor
    · intro h
      rw [← Qatlib.Papers.NonlinBool08.MainResults.MaioranaMcFarland.neg_bvec c]
      exact eq_neg_of_add_eq_zero_left h
    · rintro rfl
      exact Qatlib.Papers.NonlinBool08.MainResults.MaioranaMcFarland.add_self_bvec b
  simp only [hf, ← Int.cast_sum, sum_eps_dot, he]
  split_ifs <;> push_cast <;> rfl

/-- Walsh orthogonality recovers the attenuated eigenvalue from the
noisy outcome law. -/
theorem noisy_bell_character_mean {m : ℕ} (p : ℝ) (weight : BVec m → ℕ)
    (eigenvalues : BVec m → ℝ) (b : BVec m) :
    (∑ a, noisyBellMass p weight eigenvalues a * bellCharacter b a) =
      attenuation p (weight b) * eigenvalues b := by
  classical
  unfold noisyBellMass
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (c : BVec m) :
      (∑ a, bellCharacter c a * (attenuation p (weight c) * eigenvalues c) * bellCharacter b a) =
        (if c = b then (2 : ℝ) ^ m else 0) * (attenuation p (weight c) * eigenvalues c) := by
    rw [← sum_bell_character_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

/-- An outcome distribution with the noisy Bell weights gives an unbiased
corrected score whenever the calibration amplitude is positive. -/
theorem corrected_score_unbiased {m : ℕ} (p : ℝ) (hp : p < 1)
    (weight : BVec m → ℕ) (eigenvalues : BVec m → ℝ) (P : FinDist (BVec m))
    (hP : ∀ a, P.prob a = noisyBellMass p weight eigenvalues a) (b : BVec m) :
    P.expect (correctedScore p (weight b) b) = eigenvalues b := by
  have ha : 0 < attenuation p (weight b) := pow_pos (sub_pos.mpr hp) _
  simp only [FinDist.expect, correctedScore, hP, ← mul_div_assoc, ← Finset.sum_div,
    noisy_bell_character_mean]
  exact mul_div_cancel_left₀ _ ha.ne'

/-- The corrected character has magnitude equal to the reciprocal of
the positive attenuation. -/
theorem abs_corrected_score {m : ℕ} (p : ℝ) (hp : p < 1) (w : ℕ) (b a : BVec m) :
    |correctedScore p w b a| = 1 / attenuation p w := by
  have ha : 0 < attenuation p w := pow_pos (sub_pos.mpr hp) _
  simp [correctedScore, bellCharacter, abs_div, abs_of_pos ha, ← Int.cast_abs, abs_eps]

/-- The sample threshold of Eq. (S122), expressed through the attenuation,
makes the two-sided Hoeffding bound at most the target failure probability. -/
theorem calibration_tail_le (a ε δ : ℝ) (N : ℕ)
    (ha : 0 < a) (hε : 0 < ε) (hδ : 0 < δ)
    (hN : 2 / (ε ^ 2 * a ^ 2) * Real.log (2 / δ) ≤ (N : ℝ)) :
    2 * Real.exp (-(N : ℝ) * ε ^ 2 * a ^ 2 / 2) ≤ δ := by
  have hd : 0 < ε ^ 2 * a ^ 2 := by positivity
  have hlog : Real.log (2 / δ) ≤ (N : ℝ) * ε ^ 2 * a ^ 2 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd] at hN
    apply (le_div_iff₀ (by norm_num)).mpr
    nlinarith only [hN]
  calc
    _ ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ = δ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp

/-- Independent noisy Bell outcomes yield the additive error guarantee
of Eq. (S122) for one specified coefficient. -/
theorem noisy_bell_tail {m : ℕ} (p : ℝ) (hp : p < 1) (weight : BVec m → ℕ)
    (eigenvalues : BVec m → ℝ) (P : FinDist (BVec m))
    (hP : ∀ a, P.prob a = noisyBellMass p weight eigenvalues a) (b : BVec m)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) {N : ℕ} (hN : 0 < N)
    (hsamples : 2 / (ε ^ 2 * attenuation p (weight b) ^ 2) * Real.log (2 / δ) ≤ (N : ℝ)) :
    eventMass (independent (I := Fin N) (fun _ => P))
      (fun ω => ε ≤ |(∑ i, correctedScore p (weight b) b (ω i)) / N - eigenvalues b|) ≤ δ := by
  classical
  let a := attenuation p (weight b)
  have ha : 0 < a := pow_pos (sub_pos.mpr hp) _
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  let w : Fin N → ℝ := fun _ => (N : ℝ)⁻¹
  let f : Fin N → BVec m → ℝ := fun _ => correctedScore p (weight b) b
  have hrange (i : Fin N) (z : BVec m) : f i z ∈ Set.Icc (-(1 / a)) (1 / a) :=
    abs_le.mp (abs_corrected_score p hp (weight b) b z).le
  have hden : (∑ i : Fin N, (w i) ^ 2 * (1 / a - -(1 / a)) ^ 2) =
      4 / ((N : ℝ) * a ^ 2) := by
    simp [w]
    field_simp
    ring
  have hcenter : (independent (I := Fin N) (fun _ => P)).expect (weightedSum w f) = eigenvalues b := by
    rw [independent_weighted_expectation]
    simp [w, f, corrected_score_unbiased p hp weight eigenvalues P hP, hNreal.ne']
  have haverage (ω : Fin N → BVec m) :
      weightedSum w f ω = (∑ i, correctedScore p (weight b) b (ω i)) / N := by
    simp [weightedSum, w, f, ← Finset.mul_sum, div_eq_inv_mul]
  have ht := independent_weighted_hoeffding (fun _ : Fin N => P) w f
    (fun _ => -(1 / a)) (fun _ => 1 / a) ε (by intro; linarith [show 0 < 1 / a by positivity])
    hrange hε (by rw [hden]; positivity)
  rw [hcenter, hden] at ht
  simp_rw [haverage] at ht
  have hexp : -2 * ε ^ 2 / (4 / ((N : ℝ) * a ^ 2)) = -(N : ℝ) * ε ^ 2 * a ^ 2 / 2 := by
    field_simp
    ring
  rw [hexp] at ht
  exact ht.trans (calibration_tail_le a ε δ N ha hε hδ hsamples)

end Qatlib.Papers.PauliBounds23.LearningBounds
