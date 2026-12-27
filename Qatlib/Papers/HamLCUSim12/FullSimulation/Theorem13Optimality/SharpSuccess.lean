/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.Multiproduct.Theorem3Signed.Theorem3

@[expose] public section

/-!
# When does the success bound of Appendix A hold?

For the single accepted outcome of Figure 3 in [ChildsWiebe2012], impose the
coefficientwise condition (A3) on the two ancillary unitaries. On a normalized
input, the best success probability can be written using the signed mass, the
absolute mass and a signed sum of squared distances between the selected states.
One pair of unitaries attains this probability on every input.

The bound in (A7) holds for all admissible protocols precisely when this signed
sum is nonnegative. For branches at operator distance at most `Δ` across opposite
signs, multiplying the proposed failure bound by `1 - Δ² / 4` gives a valid
lower bound. The deferred circuit of Theorem 3 achieves the optimum even for
distant branches. Distances within each sign class give an upper bound on its
failure probability that is independent of the number of terms.

## References

* [Childs and Wiebe, 2012][ChildsWiebe2012], arXiv:1202.5822v1, Appendix A, pp. 15–17.
-/

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.ResetDiscard
open Qatlib.Papers.HamLCUSim12.LCUDeferred
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.FullSimulation.Theorem13Optimality

variable {J I : Type} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]

/-- The two ancillary gates satisfy (A3), with a positive real multiplier,
initial label `z` and sole accepted label `z`. -/
def Admissible (z : J) (c : J → ℝ) (A B : Matrix J J ℂ) : Prop :=
  A ∈ unitaryGroup J ℂ ∧ B ∈ unitaryGroup J ℂ ∧
    ∃ K : ℝ, 0 < K ∧ ∀ j, B z j * A j z = (K : ℂ) * c j

/-- Ordered pairs of branch outputs, weighted by the signed coefficient products.
Pairs of opposite signs contribute nonpositive terms. -/
def signedSpread (c : J → ℝ) (U : J → Matrix I I ℂ) (ψ : QState I) : ℝ :=
  ∑ i, ∑ j, c i * c j * ‖stateVector ((U i - U j) *ᵥ ψ)‖ ^ 2

/-- The value of the optimum written in terms of the signed pair sum. -/
def sharpSuccess (c : J → ℝ) (U : J → Matrix I I ℂ) (ψ : QState I) : ℝ :=
  ((∑ j, c j) ^ 2 - signedSpread c U ψ / 2) / (∑ j, |c j|) ^ 2

omit [DecidableEq J] in
/-- The discrepancy between the squared norm of the weighted sum and the
squared signed mass is exactly half the signed sum of squared distances,
with a minus sign. This identity permits zero coefficients. -/
theorem signed_output_norm (c : J → ℝ) (U : J → Matrix I I ℂ)
    (hu : ∀ j, U j ∈ unitaryGroup I ℂ) (ψ : QState I) (hψ : Normalized ψ) :
    (∑ x, ‖((∑ j, (c j : ℂ) • U j) *ᵥ ψ) x‖ ^ 2) =
      (∑ j, c j) ^ 2 - signedSpread c U ψ / 2 := by
  let v := fun j => stateVector (U j *ᵥ ψ)
  have hv (j : J) : ‖v j‖ = 1 :=
    (normalized_iff_stateVector_norm _).mp (normalized_applyGate (hu j) hψ)
  have mean : stateVector ((∑ j, (c j : ℂ) • U j) *ᵥ ψ) = nearbyLCUMean c v := by
    apply WithLp.ofLp_injective
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, nearbyLCUMean, v, stateVector,
      WithLp.ofLp_sum, WithLp.ofLp_smul]
  change MeasureProb _ Finset.univ = _
  rw [← stateVector_norm_sq, mean, nearbyLCUMean_norm_sq, sq, Finset.sum_mul_sum]
  unfold signedSpread
  simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_mulVec]
  change _ = c i * c j - c i * c j * ‖v i - v j‖ ^ 2 / 2
  rw [norm_sub_sq (𝕜 := ℂ), hv, hv]
  change _ = c i * c j - c i * c j * (1 ^ 2 - 2 * (inner ℂ (v i) (v j)).re + 1 ^ 2) / 2
  ring

/-- Every pair of ancillary unitaries satisfying (A3) obeys the corrected
state-dependent bound. -/
theorem success_le_sharp {z : J} {c : J → ℝ} {A B : Matrix J J ℂ}
    (hc : 0 < ∑ j, |c j|) (h : Admissible z c A B) (U : J → Matrix I I ℂ)
    (hu : ∀ j, U j ∈ unitaryGroup I ℂ) (ψ : QState I) (hψ : Normalized ψ) :
    Fig3SuccessProb U A B z ψ ≤ sharpSuccess c U ψ := by
  obtain ⟨hA, hB, K, _, hK⟩ := h
  have hm : ∑ j, ‖(c j : ℂ)‖ = ∑ j, |c j| := by simp [Complex.norm_real, Real.norm_eq_abs]
  have bound := theorem13Corrected J I U hu (fun j => c j) (hm.symm ▸ hc)
    A hA B hB z K hK ψ hψ
  rw [hm, signed_output_norm c U hu ψ hψ] at bound
  exact bound

/-- The same admissible pair attains the corrected success bound simultaneously
for every family of selected unitaries on the data register and every unit input. -/
theorem attain_sharp (I : Type) [Fintype I] [DecidableEq I]
    (z : J) (c : J → ℝ) (hc : 0 < ∑ j, |c j|) :
    ∃ A B : Matrix J J ℂ, Admissible z c A B ∧
      ∀ U : J → Matrix I I ℂ, (∀ j, U j ∈ unitaryGroup I ℂ) →
      ∀ ψ : QState I, Normalized ψ → Fig3SuccessProb U A B z ψ = sharpSuccess c U ψ := by
  have hm : ∑ j, ‖(c j : ℂ)‖ = ∑ j, |c j| := by simp [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨A, B, hA, hB, h⟩ := fig3SaturatingCircuit z (fun j => c j) (hm.symm ▸ hc)
  have eq (j : J) : B z j * A j z = (((∑ j, |c j|)⁻¹ : ℝ) : ℂ) * c j := by
    rw [h, hm, Complex.ofReal_inv, div_eq_inv_mul]
  refine ⟨A, B, ⟨hA, hB, _, inv_pos.mpr hc, eq⟩, fun U hu ψ hψ => ?_⟩
  rw [fig3SuccessProb_of_coeff U A B (fun j => c j) z _ eq ψ,
    signed_output_norm c U hu ψ hψ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hc), inv_pow, sharpSuccess]
  exact (div_eq_inv_mul _ _).symm

/-- Criterion for the proposed success inequality (A7) to hold on a given
input for every circuit satisfying (A3). -/
theorem printed_bound_iff (z : J) (c : J → ℝ) (hc : 0 < ∑ j, |c j|)
    (U : J → Matrix I I ℂ) (hu : ∀ j, U j ∈ unitaryGroup I ℂ)
    (ψ : QState I) (hψ : Normalized ψ) :
    (∀ A B, Admissible z c A B →
      Fig3SuccessProb U A B z ψ ≤ ((∑ j, c j) / ∑ j, |c j|) ^ 2) ↔
      0 ≤ signedSpread c U ψ := by
  have tight : sharpSuccess c U ψ ≤ ((∑ j, c j) / ∑ j, |c j|) ^ 2 ↔
      0 ≤ signedSpread c U ψ := by
    rw [sharpSuccess, div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos hc)]
    constructor <;> intro h <;> linarith
  rw [← tight]
  constructor
  · intro hyp
    obtain ⟨A, B, h, he⟩ := attain_sharp I z c hc
    exact (he U hu ψ hψ).symm.le.trans (hyp A B h)
  · exact fun h _ _ hab => (success_le_sharp hc hab U hu ψ hψ).trans h

private theorem signed_term_le (x y d Δ : ℝ) (h : x * y < 0 → d ≤ Δ) (hd : 0 ≤ d) :
    (x * y - |x| * |y|) * (Δ ^ 2 / 2) ≤ x * y * d ^ 2 := by
  rw [← abs_mul]
  rcases lt_or_ge (x * y) 0 with hn | hn
  · rw [abs_of_neg hn]
    have hsq := pow_le_pow_left₀ hd (h hn) 2
    exact (show (x * y - -(x * y)) * (Δ ^ 2 / 2) = x * y * Δ ^ 2 by ring).le.trans
      (mul_le_mul_of_nonpos_left hsq hn.le)
  · rw [abs_of_nonneg hn, sub_self, zero_mul]
    exact mul_nonneg hn (sq_nonneg _)

/-- For a circuit satisfying (A3), the proposed failure lower bound
`1 - ((∑ c) / (∑ |c|))²` is valid with the factor `1 - Δ²/4` when branches
of opposite signs are at most `Δ` apart in operator norm. In particular the
error in the original lower bound is at most quadratic in the diameter. -/
theorem nearby_failure_lower_bound {z : J} {c : J → ℝ} {A B : Matrix J J ℂ} {Δ : ℝ}
    (hc : 0 < ∑ j, |c j|) (h : Admissible z c A B) (U : J → Matrix I I ℂ)
    (hu : ∀ j, U j ∈ unitaryGroup I ℂ) (ψ : QState I) (hψ : Normalized ψ)
    (hΔ : ∀ i j, c i * c j < 0 → ‖U i - U j‖ ≤ Δ) :
    (1 - ((∑ j, c j) / ∑ j, |c j|) ^ 2) * (1 - Δ ^ 2 / 4) ≤
      1 - Fig3SuccessProb U A B z ψ := by
  have hs : ((∑ j, c j) ^ 2 - (∑ j, |c j|) ^ 2) * (Δ ^ 2 / 2) ≤ signedSpread c U ψ := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [← Finset.sum_sub_distrib, Finset.sum_mul, signedSpread]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      signed_term_le _ _ _ _ (fun hij => ?_) (norm_nonneg _)
    have hd := stateVector_mulVec_norm_le (U i - U j) ψ
    rw [(normalized_iff_stateVector_norm _).mp hψ, mul_one] at hd
    exact hd.trans (hΔ i j hij)
  refine le_trans ?_ (sub_le_sub_left (success_le_sharp hc h U hu ψ hψ) 1)
  rw [sharpSuccess, div_pow]
  field_simp
  linarith

open Qatlib.Papers.HamLCUSim12.Multiproduct.Theorem3Signed

variable {k : ℕ} {c : Fin (k + 1) → ℝ}

private theorem mass_pos (hp : ∃ j, 0 < c j) (hn : ∃ j, c j < 0) : 0 < ∑ j, |c j| := by
  rw [← cw_weight_sum]
  exact add_pos (cw_positive_weight_pos k c hp) (cw_negative_weight_pos k c hn)

/-- The mass factor in the preceding bound is exactly the expression from
Appendix A when coefficients of both signs occur. -/
theorem failure_mass_eq (hp : ∃ j, 0 < c j) (hn : ∃ j, c j < 0) :
    1 - ((∑ j, c j) / ∑ j, |c j|) ^ 2 = 4 * paperKappa c / (paperKappa c + 1) ^ 2 := by
  have hd : ∑ j, c j = cwPositiveWeight k c - cwNegativeWeight k c := by
    unfold cwPositiveWeight cwNegativeWeight cwPositiveTerms cwNegativeTerms
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy (c j) 0 with h | h | h
    · simp [h, not_lt.mpr h.le, abs_of_neg h]
    · simp [h]
    · simp [h, not_lt.mpr h.le]
  have hr : paperKappa c = cwPositiveWeight k c / cwNegativeWeight k c := by
    simp only [paperKappa, cwPositiveWeight, cwNegativeWeight, cwPositiveTerms,
      cwNegativeTerms, Finset.sum_filter]
  rw [hd, hr, ← cw_weight_sum]
  have h₁ := cw_positive_weight_pos k c hp
  have h₂ := cw_negative_weight_pos k c hn
  field_simp
  ring

/-- The actual deferred circuit of Theorem 3 attains the Figure 3 optimum
for each normalized input, for nonzero coefficients of both signs. This
comparison requires no closeness hypothesis on the selected unitaries. -/
theorem deferred_attains (hk : 1 ≤ k) (hc : ∀ j, c j ≠ 0)
    (hp : ∃ j, 0 < c j) (hn : ∃ j, c j < 0) (U : Fin (k+1) → Matrix I I ℂ)
    (hu : ∀ j, U j ∈ unitaryGroup I ℂ) (ψ : QState I) (hψ : Normalized ψ) :
    cwFailureProbCorrected k c U ψ = 1 - sharpSuccess c U ψ := by
  have eq : (∑ j, c j • U j) = ∑ j, (c j : ℂ) • U j := by
    ext i l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [cwFailureProbCorrected_complement k c U hu hc hp hn ψ hψ, sharpSuccess,
    ← signed_output_norm c U hu ψ hψ, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [theorem3LCUFiberCorrected k I hk U hu c hc hp hn ψ, eq, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mass_pos hp hn), div_pow]

/-- No choice of ancillary gates satisfying (A3) beats the deferred Theorem 3
circuit on the designated outcome. This statement compares the actual failure
probabilities without assuming (A7). -/
theorem deferred_optimal (hk : 1 ≤ k) (hc : ∀ j, c j ≠ 0)
    (hp : ∃ j, 0 < c j) (hn : ∃ j, c j < 0) (U : Fin (k+1) → Matrix I I ℂ)
    (hu : ∀ j, U j ∈ unitaryGroup I ℂ) (ψ : QState I) (hψ : Normalized ψ)
    {z : Fin (k+1)} {A B : Matrix (Fin (k+1)) (Fin (k+1)) ℂ} (h : Admissible z c A B) :
    cwFailureProbCorrected k c U ψ ≤ 1 - Fig3SuccessProb U A B z ψ := by
  rw [deferred_attains hk hc hp hn U hu ψ hψ]
  exact sub_le_sub_left (success_le_sharp (mass_pos hp hn) h U hu ψ hψ) 1

/-- At finite distance `Δ`, the loss in the proposed lower bound on the actual
failure probability of the deferred protocol is at most the fraction `Δ²/4`.
Only the distances across signs enter the lower bound. -/
theorem deferred_nearby (hk : 1 ≤ k) (hc : ∀ j, c j ≠ 0)
    (hp : ∃ j, 0 < c j) (hn : ∃ j, c j < 0) (U : Fin (k+1) → Matrix I I ℂ)
    (hu : ∀ j, U j ∈ unitaryGroup I ℂ) (ψ : QState I) (hψ : Normalized ψ)
    {Δ : ℝ} (hΔ : ∀ i j, c i * c j < 0 → ‖U i - U j‖ ≤ Δ) :
    4 * paperKappa c / (paperKappa c + 1) ^ 2 * (1 - Δ ^ 2 / 4) ≤
      cwFailureProbCorrected k c U ψ := by
  obtain ⟨A, B, h, he⟩ := attain_sharp I 0 c (mass_pos hp hn)
  rw [← failure_mass_eq hp hn, deferred_attains hk hc hp hn U hu ψ hψ, ← he U hu ψ hψ]
  exact nearby_failure_lower_bound (mass_pos hp hn) h U hu ψ hψ hΔ

/-- Write `p = 4κ/(κ+1)²` for the proposed lower bound. When branches within
each sign class have diameter at most `Δ`, the actual failure probability of
the deferred circuit is at most `p + (2 - p) Δ²/4`. The number of branches
does not enter the error term. -/
theorem deferred_same_sign (hk : 1 ≤ k) (hc : ∀ j, c j ≠ 0)
    (hp : ∃ j, 0 < c j) (hn : ∃ j, c j < 0) (U : Fin (k+1) → Matrix I I ℂ)
    (hu : ∀ j, U j ∈ unitaryGroup I ℂ) (ψ : QState I) (hψ : Normalized ψ)
    {Δ : ℝ} (hΔ : ∀ i j, 0 < c i * c j → ‖U i - U j‖ ≤ Δ) :
    let p := 4 * paperKappa c / (paperKappa c + 1) ^ 2
    cwFailureProbCorrected k c U ψ ≤ p + (2 - p) * Δ ^ 2 / 4 := by
  have hs : signedSpread c U ψ ≤ ((∑ j, c j) ^ 2 + (∑ j, |c j|) ^ 2) * (Δ ^ 2 / 2) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [← Finset.sum_add_distrib, Finset.sum_mul, signedSpread]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hd : -c i * c j < 0 → ‖stateVector ((U i - U j) *ᵥ ψ)‖ ≤ Δ := by
      intro hij
      rw [neg_mul, neg_lt_zero] at hij
      have hv := stateVector_mulVec_norm_le (U i - U j) ψ
      rw [(normalized_iff_stateVector_norm _).mp hψ, mul_one] at hv
      exact hv.trans (hΔ i j hij)
    have h := signed_term_le _ _ _ _ hd (norm_nonneg _)
    rw [neg_mul, abs_neg] at h
    linarith
  dsimp only
  rw [← failure_mass_eq hp hn, deferred_attains hk hc hp hn U hu ψ hψ, sharpSuccess, div_pow]
  have hm := mass_pos hp hn
  field_simp
  linarith

end Qatlib.Papers.HamLCUSim12.FullSimulation.Theorem13Optimality
