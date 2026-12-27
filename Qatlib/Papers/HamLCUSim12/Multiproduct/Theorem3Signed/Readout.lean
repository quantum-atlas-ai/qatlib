/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.Multiproduct.Theorem3Signed.Theorem3

@[expose] public section

/-!
# Addition and subtraction outcomes in the signed LCU circuit

The deferred circuit of [ChildsWiebe2012] first reads the addition flags.
If those flags are zero it reads the final subtraction bit. We compute the
amplitude with precisely that bit set in `cwOutputCorrected` and split the
total failure mass of `cwProtocolCorrected` into two disjoint events.

The bound in Eq. (6) holds for the joint probability of successful
additions and failed subtraction. A three-term example distinguishes this
probability from the conditional probability described before Eq. (9).

## References

* [Childs and Wiebe, 2012][ChildsWiebe2012], arXiv:1202.5822v1, pp. 2–3.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.ResetDiscard
open Qatlib.Papers.HamLCUSim12.LCUDeferred
open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.Multiproduct.Theorem3Signed.Readout

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ## Measurement events -/

/-- Only the final subtraction bit is set. -/
def subtractionFlag (k : ℕ) (c : Fin (k+1) → ℝ) :=
  Function.update (cwZero k) (cwControlBit k c) true

/-- The other flags are zero, leaving both values of the final bit possible. -/
def additionsPassed (k : ℕ) (c : Fin (k+1) → ℝ) : Finset (Fin (k+1) → Bool) :=
  {cwZero k, subtractionFlag k c}

/-- Measuring the final bit as true without imposing any condition on the others. -/
def finalBitSet (k : ℕ) (c : Fin (k+1) → ℝ) : Finset (Fin (k+1) → Bool) :=
  Finset.univ.filter fun z => z (cwControlBit k c)

private theorem flag_ne_zero (k : ℕ) (c : Fin (k+1) → ℝ) : subtractionFlag k c ≠ cwZero k := by
  intro he
  have h := congrFun he (cwControlBit k c)
  simp [subtractionFlag, cwZero] at h

/-- The first measurement checks every ancilla other than the final control bit. -/
theorem mem_additionsPassed (k : ℕ) (c : Fin (k+1) → ℝ) (z : Fin (k+1) → Bool) :
    z ∈ additionsPassed k c ↔ ∀ j, j ≠ cwControlBit k c → z j = false := by
  simp only [additionsPassed, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl) j hj
    · rfl
    · simp [subtractionFlag, hj, cwZero]
  intro hz
  cases he : z (cwControlBit k c)
  · left
    funext j
    by_cases h : j = cwControlBit k c
    · subst j; exact he
    exact hz j h
  · right
    funext j
    by_cases h : j = cwControlBit k c
    · subst j; simp [he, subtractionFlag]
    simp [subtractionFlag, h, hz j h, cwZero]

/-- Born probability of passing the addition checks. -/
def passProbability (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (ψ : QState I) : ℝ :=
  MeasureProb (cwOutputCorrected k c U ψ) (additionsPassed k c ×ˢ Finset.univ)

/-- Born probability of the joint outcome with successful additions and failed subtraction. -/
def jointProbability (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (ψ : QState I) : ℝ :=
  MeasureProb (cwOutputCorrected k c U ψ) ({subtractionFlag k c} ×ˢ Finset.univ)

/-- Born probability of an addition failure, excluding both outcomes that pass all additions. -/
def additionFailure (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (ψ : QState I) : ℝ :=
  MeasureProb (cwOutputCorrected k c U ψ)
    (((Finset.univ.erase (cwZero k)).erase (subtractionFlag k c)) ×ˢ Finset.univ)

/-- Probability of a true subtraction bit in the state conditioned on all additions passing. -/
def conditionalProbability (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (ψ : QState I) : ℝ :=
  MeasureProb (PostMeasure (cwOutputCorrected k c U ψ) (additionsPassed k c ×ˢ Finset.univ))
    (finalBitSet k c ×ˢ Finset.univ)

/-- The postmeasurement probability includes the mass of the passing event as a divisor. -/
theorem conditional_eq_ratio (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (ψ : QState I) (hp : 0 < passProbability k c U ψ) :
    conditionalProbability k c U ψ = jointProbability k c U ψ / passProbability k c U ψ := by
  have h : (additionsPassed k c ×ˢ (Finset.univ : Finset I)) ∩
      (finalBitSet k c ×ˢ Finset.univ) = {subtractionFlag k c} ×ˢ Finset.univ := by
    ext ⟨z, x⟩
    simp only [additionsPassed, finalBitSet, Finset.mem_inter, Finset.mem_product, Finset.mem_univ,
      Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_true, true_and]
    constructor
    · rintro ⟨(rfl | rfl), hz⟩
      · simp [cwZero] at hz
      · rfl
    · rintro rfl
      simp [subtractionFlag]
  unfold conditionalProbability
  rw [measureProb_postMeasure hp, h]
  rfl

/-- The circuit's total failure mass splits into disjoint Born events. -/
theorem failure_split (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (ψ : QState I) :
    cwFailureProbCorrected k c U ψ = additionFailure k c U ψ + jointProbability k c U ψ := by
  unfold cwFailureProbCorrected additionFailure jointProbability MeasureProb
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product, Finset.sum_singleton]
  exact (Finset.sum_erase_add _ _ (Finset.mem_erase.mpr
    ⟨flag_ne_zero k c, Finset.mem_univ _⟩)).symm

/-! ## The branch with a single set bit -/

private theorem last_bit_branches {k : ℕ} (i : Fin k) (κ : ℝ)
    (Cx Cy : Matrix ((Fin k → Bool) × I) ((Fin k → Bool) × I) ℂ) (ψ : QState I) (x : I) :
    (lcuLevelGateCorrected k i (vKappaSource κ) Cx Cy *ᵥ TensorState (Ket (fun _ => false)) ψ)
      (flipLCUBit i ((fun _ => false), x)) =
    ∑ b : Fin 2, (vKappaSource κ)ᴴ 1 b * vKappaSource κ b 0 *
      (splitLCUBranch i Cx Cy b *ᵥ
        TensorState (Ket (fun _ : {j : Fin k // j ≠ i} => false)) ψ) (fun _ => false, x) := by
  change ApplyGate (lcuLevelGateCorrected k i (vKappaSource κ) Cx Cy)
    (TensorState (Ket (fun _ : Fin k => false)) ψ) _ = _
  rw [lcuLevelGateCorrected_fig3, splitLCU_zero_input, applyGate_relabelGate,
    ← splitLCUBit_one_inv]
  simp only [relabelState, Function.comp_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  exact fig3Fiber _ _ _ _ _ _ _

private theorem rotation_factors (κ : ℝ) (hκ : 0 ≤ κ) :
    (vKappaSource κ)ᴴ 1 0 * vKappaSource κ 0 0 = -((Real.sqrt κ / (κ+1) : ℝ) : ℂ) ∧
    (vKappaSource κ)ᴴ 1 1 * vKappaSource κ 1 0 = ((Real.sqrt κ / (κ+1) : ℝ) : ℂ) := by
  have h : 0 < κ+1 := by linarith
  have hs : Real.sqrt (κ+1) ≠ 0 := by positivity
  have he : Real.sqrt (κ/(κ+1)) * (Real.sqrt (κ+1))⁻¹ = Real.sqrt κ / (κ+1) := by
    rw [Real.sqrt_div hκ]
    field_simp
    linear_combination -(Real.sqrt κ) * Real.sq_sqrt h.le
  have hc := congrArg Complex.ofReal he
  push_cast at hc
  constructor <;> simp [vKappaSource, Matrix.conjTranspose_apply] <;> linear_combination (norm := ring) hc

private theorem last_bit_corner {k : ℕ} (i : Fin k) (κ : ℝ) (hκ : 0 ≤ κ)
    (Cx Cy : Matrix ((Fin k → Bool) × I) ((Fin k → Bool) × I) ℂ)
    (hy : IndependentLCUBit i Cy) (ψ : QState I) (x : I) :
    (lcuLevelGateCorrected k i (vKappaSource κ) Cx Cy *ᵥ TensorState (Ket (fun _ => false)) ψ)
      (flipLCUBit i ((fun _ => false), x)) =
    ((Real.sqrt κ / (κ+1) : ℝ) : ℂ) *
      ((Cy *ᵥ TensorState (Ket (fun _ : Fin k => false)) ψ) (fun _ => false, x) -
       (Cx *ᵥ TensorState (Ket (fun _ : Fin k => false)) ψ) (fun _ => false, x)) := by
  rw [last_bit_branches, Fin.sum_univ_two, (rotation_factors κ hκ).1,
    (rotation_factors κ hκ).2, splitLCUBranch_corner, splitLCUBranch_corner]
  simp only [show (1 : Fin 2) ≠ 0 by decide, ite_true, ite_false, splitLCUBit_zero_inv,
    splitLCUBit_one_inv]
  have he : (∑ y : I, Cy (flipLCUBit i ((fun _ : Fin k => false), x))
      (flipLCUBit i ((fun _ : Fin k => false), y)) * ψ y) =
      ∑ y : I, Cy ((fun _ : Fin k => false), x) ((fun _ : Fin k => false), y) * ψ y := by
    apply Finset.sum_congr rfl
    intro y _
    rw [hy ((fun _ : Fin k => false), x) ((fun _ : Fin k => false), y)]
  rw [he, mask_zero_corner, mask_zero_corner]
  ring

private theorem kappa_eq (k : ℕ) (c : Fin (k+1) → ℝ) :
    paperKappa c = cwPositiveWeight k c / cwNegativeWeight k c := by
  simp only [paperKappa, cwPositiveWeight, cwNegativeWeight, cwPositiveTerms, cwNegativeTerms,
    Finset.sum_filter]

/-- With the addition flags zero and the subtraction bit set, the two
normalized sign-group means occur with equal amplitudes. -/
theorem joint_vector (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (hc : ∀ q, c q ≠ 0) (hp : ∃ q, 0 < c q) (hn : ∃ q, c q < 0) (ψ : QState I) :
    stateVector (fun x => cwOutputCorrected k c U ψ (subtractionFlag k c, x)) =
      (-((Real.sqrt (paperKappa c) / (paperKappa c + 1) : ℝ) : ℂ)) •
        (cwStateMeanPositive k c U ψ + cwStateMeanNegative k c U ψ) := by
  have hy : IndependentLCUBit (cwControlBit k c) (-cwNegativeCircuitCorrected k c U) :=
    independentLCUBit_neg _ _ (chainCircuitCorrected_independent _ _
      (cw_negative_tail_fresh k c U hc hn))
  have hκ : 0 ≤ cwPositiveWeight k c / cwNegativeWeight k c :=
    div_nonneg (cw_positive_weight_pos k c hp).le (cw_negative_weight_pos k c hn).le
  ext x
  change cwOutputCorrected k c U ψ (flipLCUBit (cwControlBit k c) (cwZero k, x)) = _
  unfold cwOutputCorrected ApplyGate cwZero
  rw [cwProtocolCorrected_decompose, last_bit_corner _ _ hκ _ _ hy]
  obtain ⟨hA, hB⟩ := cw_prefixes_zero_corner k c U hp hn ψ x
  unfold cwZero at hA hB
  simp only [Matrix.neg_mulVec, Pi.neg_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  rw [hA, hB, cw_positive_mean_coordinate, cw_negative_mean_coordinate, kappa_eq]
  ring

/-- The joint probability has the exact factor `κ / (κ + 1)²` multiplying
the squared norm of the sum of the two means. -/
theorem joint_formula (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (hc : ∀ q, c q ≠ 0) (hp : ∃ q, 0 < c q) (hn : ∃ q, c q < 0) (ψ : QState I) :
    jointProbability k c U ψ = paperKappa c / (paperKappa c + 1)^2 *
      ‖cwStateMeanPositive k c U ψ + cwStateMeanNegative k c U ψ‖^2 := by
  have hκ : 0 ≤ paperKappa c := (kappa_eq k c).symm ▸
    div_nonneg (cw_positive_weight_pos k c hp).le (cw_negative_weight_pos k c hn).le
  have he : jointProbability k c U ψ =
      ‖stateVector (fun x => cwOutputCorrected k c U ψ (subtractionFlag k c, x))‖^2 := by
    rw [stateVector_norm_sq]
    unfold jointProbability MeasureProb
    rw [Finset.sum_product, Finset.sum_singleton]
    rfl
  rw [he, joint_vector k c U hc hp hn, norm_smul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, div_pow, Real.sq_sqrt hκ]

/-- Theorem 3, Eq. (6), for the joint failure event. This estimate does
not require a distance bound between the unitaries. -/
theorem joint_bound (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (hU : ∀ q, U q ∈ Matrix.unitaryGroup I ℂ)
    (hc : ∀ q, c q ≠ 0) (hp : ∃ q, 0 < c q) (hn : ∃ q, c q < 0)
    (ψ : QState I) (hψ : Normalized ψ) :
    jointProbability k c U ψ ≤ 4 * paperKappa c / (paperKappa c + 1)^2 := by
  have hv (q : Fin (k+1)) : ‖stateVector (U q *ᵥ ψ)‖ = 1 :=
    (normalized_iff_stateVector_norm _).mp (normalized_applyGate (hU q) hψ)
  have ha := cw_positive_coeff_normalized k c hp
  have hb := cw_negative_coeff_normalized k c hn
  have hA : ‖cwStateMeanPositive k c U ψ‖ ≤ 1 := nearbyLCUMean_norm_le_one _ _ ha.1 ha.2 hv
  have hB : ‖cwStateMeanNegative k c U ψ‖ ≤ 1 := nearbyLCUMean_norm_le_one _ _ hb.1 hb.2 hv
  have hsum : ‖cwStateMeanPositive k c U ψ + cwStateMeanNegative k c U ψ‖ ≤ 2 :=
    (norm_add_le _ _).trans ((add_le_add hA hB).trans_eq (by norm_num))
  have hκ : 0 ≤ paperKappa c := by
    rw [kappa_eq]
    exact div_nonneg (cw_positive_weight_pos k c hp).le (cw_negative_weight_pos k c hn).le
  rw [joint_formula k c U hc hp hn]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum 2)
    (by positivity : 0 ≤ paperKappa c / (paperKappa c + 1)^2)).trans_eq (by ring)

/-! ## The two disjoint contributions to the total failure probability -/

private theorem pass_eq (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (ψ : QState I) :
    passProbability k c U ψ =
      ‖stateVector (fun x => cwOutputCorrected k c U ψ (cwZero k, x))‖^2 +
        jointProbability k c U ψ := by
  rw [stateVector_norm_sq]
  unfold passProbability additionsPassed jointProbability MeasureProb
  rw [Finset.sum_product, Finset.sum_pair (flag_ne_zero k c).symm, Finset.sum_product,
    Finset.sum_singleton]
  rfl

/-- With normalized input and unitary payloads, the two addition events
are complementary. -/
theorem addition_complement (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (hU : ∀ q, U q ∈ Matrix.unitaryGroup I ℂ)
    (hc : ∀ q, c q ≠ 0) (hp : ∃ q, 0 < c q) (hn : ∃ q, c q < 0)
    (ψ : QState I) (hψ : Normalized ψ) :
    additionFailure k c U ψ = 1 - passProbability k c U ψ := by
  have hf := cwFailureProbCorrected_complement k c U hU hc hp hn ψ hψ
  rw [failure_split] at hf
  rw [pass_eq, stateVector_norm_sq]
  unfold MeasureProb BornProb
  exact (eq_sub_of_add_eq hf).trans (by ring)

/-- The probability that the addition flags are zero is a weighted sum
of the squared norms of the two sign-group means. -/
theorem pass_formula (k : ℕ) (hk : 1 ≤ k) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (hU : ∀ q, U q ∈ Matrix.unitaryGroup I ℂ)
    (hc : ∀ q, c q ≠ 0) (hp : ∃ q, 0 < c q) (hn : ∃ q, c q < 0) (ψ : QState I) :
    let a := cwPositiveWeight k c
    let b := cwNegativeWeight k c
    passProbability k c U ψ =
      a/(a+b) * ‖cwStateMeanPositive k c U ψ‖^2 + b/(a+b) * ‖cwStateMeanNegative k c U ψ‖^2 := by
  intro a b
  have ha : 0 < a := cw_positive_weight_pos k c hp
  have hb : 0 < b := cw_negative_weight_pos k c hn
  have hs := add_pos ha hb
  have hpq : a/(a+b) + b/(a+b) = 1 := by field_simp
  have hratio : paperKappa c / (paperKappa c + 1)^2 = a/(a+b) * (b/(a+b)) := by
    rw [kappa_eq]
    change a/b / (a/b+1)^2 = _
    field_simp
  rw [pass_eq, joint_formula k c U hc hp hn, hratio,
    cw_success_vector_signed_mix k hk c U hU hc hp hn ψ,
    nearby_signed_mix_norm_sq _ _ hpq, sub_add_cancel]

/-- Theorem 3, Eq. (5), for the measured event that some addition fails.
The distance hypothesis uses the Euclidean operator norm. -/
theorem addition_bound (k : ℕ) (hk : 1 ≤ k) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (hU : ∀ q, U q ∈ Matrix.unitaryGroup I ℂ)
    (hc : ∀ q, c q ≠ 0) (hp : ∃ q, 0 < c q) (hn : ∃ q, c q < 0)
    {Δ : ℝ} (hΔ : ∀ q r, ‖U q - U r‖ ≤ Δ) (ψ : QState I) (hψ : Normalized ψ) :
    additionFailure k c U ψ ≤ k * Δ^2 / 4 := by
  have hclose (q r : Fin (k+1)) (v : QState I) (hv : Normalized v) :
      ∑ i, ‖((U q - U r) *ᵥ v) i‖^2 ≤ Δ^2 := by
    have hh := stateVector_mulVec_norm_le (U q - U r) v
    rw [(normalized_iff_stateVector_norm _).mp hv, mul_one] at hh
    have hh' := pow_le_pow_left₀ (norm_nonneg _) (hh.trans (hΔ q r)) 2
    rw [stateVector_norm_sq] at hh'
    exact hh'
  let a := cwPositiveWeight k c
  let b := cwNegativeWeight k c
  let p := a/(a+b)
  let q := b/(a+b)
  let A := cwStateMeanPositive k c U ψ
  let B := cwStateMeanNegative k c U ψ
  have ha : 0 < a := cw_positive_weight_pos k c hp
  have hb : 0 < b := cw_negative_weight_pos k c hn
  have hp₀ : 0 ≤ p := div_nonneg ha.le (add_pos ha hb).le
  have hq₀ : 0 ≤ q := div_nonneg hb.le (add_pos ha hb).le
  have hpq : p + q = 1 := by unfold p q; field_simp
  have he : additionFailure k c U ψ = p*(1-‖A‖^2) + q*(1-‖B‖^2) := by
    rw [addition_complement k c U hU hc hp hn ψ hψ, pass_formula k hk c U hU hc hp hn ψ]
    change 1 - (p * ‖A‖^2 + q * ‖B‖^2) = _
    linear_combination -hpq
  rw [he]
  by_cases h : k = 1
  · have hs := cw_sign_cards k c hc
    have hu := Finset.card_pos.mpr (cw_positive_nonempty k c hp)
    have hv := Finset.card_pos.mpr (cw_negative_nonempty k c hn)
    have hA : ‖A‖ = 1 := cw_positive_mean_singleton_norm k c U hU hp (by omega) ψ hψ
    have hB : ‖B‖ = 1 := cw_negative_mean_singleton_norm k c U hU hn (by omega) ψ hψ
    rw [hA, hB]
    norm_num
    positivity
  have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  obtain ⟨_, _, hA, hB⟩ := cw_state_means_bounds k c U hU hp hn Δ hclose ψ hψ
  calc
    _ ≤ p * (Δ^2/2) + q * (Δ^2/2) :=
      add_le_add (mul_le_mul_of_nonneg_left hA hp₀) (mul_le_mul_of_nonneg_left hB hq₀)
    _ = Δ^2/2 := by rw [← add_mul, hpq, one_mul]
    _ ≤ _ := by nlinarith [sq_nonneg Δ]

/-- The circuit's actual failure split and both individual bounds imply
the same total bound as `theorem3_signed_lcu`. -/
theorem split_bounds (k : ℕ) (hk : 1 ≤ k) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (hU : ∀ q, U q ∈ Matrix.unitaryGroup I ℂ)
    (hc : ∀ q, c q ≠ 0) (hp : ∃ q, 0 < c q) (hn : ∃ q, c q < 0)
    {Δ : ℝ} (hΔ : ∀ q r, ‖U q - U r‖ ≤ Δ) (ψ : QState I) (hψ : Normalized ψ) :
    cwFailureProbCorrected k c U ψ = additionFailure k c U ψ + jointProbability k c U ψ ∧
    additionFailure k c U ψ ≤ k * Δ^2 / 4 ∧
    jointProbability k c U ψ ≤ 4 * paperKappa c / (paperKappa c + 1)^2 ∧
    cwFailureProbCorrected k c U ψ ≤ k * Δ^2 / 4 + 4 * paperKappa c / (paperKappa c + 1)^2 := by
  have ha := addition_bound k hk c U hU hc hp hn hΔ ψ hψ
  have hb := joint_bound k c U hU hc hp hn ψ hψ
  exact ⟨failure_split k c U ψ, ha, hb, (failure_split k c U ψ).le.trans (add_le_add ha hb)⟩

/-! ## The spare ancilla of the register implementation -/

/-- In the register layout the positive chain starts from a lifted payload.
Its head slot, bit zero, stays at zero. Including that slot in the addition
checks has no effect on the observed probabilities. -/
theorem spare_bit_zero (k : ℕ) (c : Fin (k+1) → ℝ) (U : Fin (k+1) → Matrix I I ℂ)
    (hc : ∀ q, c q ≠ 0) (hp : ∃ q, 0 < c q) (hn : ∃ q, c q < 0) (ψ : QState I)
    (z : Fin (k+1) → Bool) (hz : z 0 = true) (x : I) :
    cwOutputCorrected k c U ψ (z, x) = 0 := by
  have hcards := cw_sign_cards k c hc
  have hp₀ := Finset.card_pos.mpr (cw_positive_nonempty k c hp)
  have hn₀ := Finset.card_pos.mpr (cw_negative_nonempty k c hn)
  have hlt : (cwPositiveTerms k c).card < k+1 := by omega
  have hbit : (0 : Fin (k+1)) ≠ cwControlBit k c := by
    intro he
    have hh := congrArg Fin.val he
    simp only [cwControlBit, Fin.val_zero, Nat.mod_eq_of_lt hlt] at hh
    omega
  have hA : PreservesLCUBit 0 (cwPositiveCircuitCorrected k c U) := by
    unfold cwPositiveCircuitCorrected
    apply chainCircuitCorrected_preserves
    have he := cwChainList_tail_fresh k 0 c U _ (cw_positive_nonempty k c hp) (by omega)
    simpa using he
  have hB : PreservesLCUBit 0 (cwNegativeCircuitCorrected k c U) := by
    unfold cwNegativeCircuitCorrected
    apply chainCircuitCorrected_preserves
    intro t ht he
    have hb := cwChainList_bit_range k (cwPositiveTerms k c).card (fun q => |c q|) U
      (cwNegativeTerms k c) (le_of_eq hcards) t (List.mem_of_mem_tail ht)
    rw [← he] at hb
    simp only [Fin.val_zero] at hb
    omega
  have hpres : PreservesLCUBit 0 (cwProtocolCorrected k c U) := by
    rw [cwProtocolCorrected_decompose]
    exact preservesLCUBit_level_other _ _ hbit _ _ _ hA (preservesLCUBit_neg _ _ hB)
  unfold cwOutputCorrected ApplyGate Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  rintro ⟨w, y⟩ _
  by_cases hw : w = cwZero k
  · subst w
    exact mul_eq_zero_of_left (hpres (z, x) (cwZero k, y) (by simp [hz, cwZero])) _
  simp [TensorState, Qatlib.Foundations.PureStateMath.Ket, hw]

/-! ## The conditional probability in Eq. (9) -/

namespace ThreeTerms

/-- Two positive terms and a negative term, with total weight one. -/
def coefficients : Fin 3 → ℝ := ![4/7, 4/7, -1/7]

/-- A conjugate pair of phases and the identity phase. -/
def phase : Fin 3 → ℂ := ![(3 + 4*Complex.I)/5, (3 - 4*Complex.I)/5, 1]

/-- The example applies each phase to the entire system. -/
def gates (I : Type) [Fintype I] [DecidableEq I] (j : Fin 3) : Matrix I I ℂ :=
  phase j • (1 : Matrix I I ℂ)

private theorem coeff_ne : ∀ q, coefficients q ≠ 0 := by
  intro q
  fin_cases q <;> norm_num [coefficients]

private theorem pos : ∃ q, 0 < coefficients q := ⟨0, by norm_num [coefficients]⟩
private theorem neg : ∃ q, coefficients q < 0 := ⟨2, by norm_num [coefficients]⟩

private theorem weights :
    cwPositiveWeight 2 coefficients = 8/7 ∧ cwNegativeWeight 2 coefficients = 1/7 := by
  rw [cwPositiveWeight, cwPositiveTerms, Finset.sum_filter, Fin.sum_univ_three,
    cwNegativeWeight, cwNegativeTerms, Finset.sum_filter, Fin.sum_univ_three]
  norm_num [coefficients]

private theorem ratio : paperKappa coefficients = 8 := by
  rw [kappa_eq, weights.1, weights.2]
  norm_num

private theorem control : cwControlBit 2 coefficients = 2 := by
  apply Fin.ext
  simp only [cwControlBit, cwPositiveTerms, Finset.card_filter]
  rw [Fin.sum_univ_three]
  norm_num [coefficients]

private theorem unitary (j : Fin 3) : gates I j ∈ Matrix.unitaryGroup I ℂ := by
  have hu : star (phase j) * phase j = 1 := by
    fin_cases j <;> norm_num [phase, Complex.ext_iff, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, gates,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, one_mul,
    smul_smul, hu, one_smul]

private theorem diameter [Nonempty I] (j r : Fin 3) : ‖gates I j - gates I r‖ ≤ 8/5 := by
  have hd : ‖phase j - phase r‖^2 ≤ (8/5 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    fin_cases j <;> fin_cases r <;>
      norm_num [phase, Complex.div_re, Complex.div_im, Complex.normSq_apply,
        Complex.mul_re, Complex.mul_im]
  rw [gates, gates, ← sub_smul, norm_smul, CStarRing.norm_one, mul_one]
  nlinarith [norm_nonneg (phase j - phase r)]

/-- The example satisfies the signed protocol assumptions with `Δ = 8/5`
and `κ = 8`. The three gates are unitary on any nonempty finite system. -/
theorem inputs [Nonempty I] :
    (∀ q, coefficients q ≠ 0) ∧ (∃ q, 0 < coefficients q) ∧ (∃ q, coefficients q < 0) ∧
    paperKappa coefficients = 8 ∧ cwControlBit 2 coefficients = 2 ∧
    (∀ q, gates I q ∈ Matrix.unitaryGroup I ℂ ∧ ‖gates I q‖ = 1) ∧
    ∀ q r, ‖gates I q - gates I r‖ ≤ 8/5 :=
  ⟨coeff_ne, pos, neg, ratio, control, fun q => ⟨unitary q, CStarRing.norm_of_mem_unitary (unitary q)⟩,
    diameter⟩

private theorem means (ψ : QState I) :
    cwStateMeanPositive 2 coefficients (gates I) ψ = (3/5 : ℂ) • stateVector ψ ∧
    cwStateMeanNegative 2 coefficients (gates I) ψ = stateVector ψ := by
  constructor
  · ext x
    rw [cw_positive_mean_coordinate, weights.1, cwPositiveTerms, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [coefficients, gates,
      phase, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Complex.real_smul, stateVector]
    ring
  · ext x
    rw [cw_negative_mean_coordinate, weights.2, cwNegativeTerms, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [coefficients, gates,
      phase, Matrix.smul_mulVec, Pi.smul_apply, Complex.real_smul, stateVector]

/-- For every normalized input the three-term example has explicit
joint and conditional masses. The total failure mass is the sum of the
addition failure mass and the joint subtraction mass. -/
theorem probabilities (ψ : QState I) (hψ : Normalized ψ) :
    jointProbability 2 coefficients (gates I) ψ = 512/2025 ∧
    passProbability 2 coefficients (gates I) ψ = 873/2025 ∧
    conditionalProbability 2 coefficients (gates I) ψ = 512/873 ∧
    additionFailure 2 coefficients (gates I) ψ = 1152/2025 ∧
    cwFailureProbCorrected 2 coefficients (gates I) ψ = 1664/2025 := by
  have hv := (normalized_iff_stateVector_norm _).mp hψ
  have hsum : (3/5 : ℂ) • stateVector ψ + stateVector ψ = (8/5 : ℂ) • stateVector ψ := by
    rw [show (8/5 : ℂ) = 3/5 + 1 by norm_num, add_smul, one_smul]
  have hj : jointProbability 2 coefficients (gates I) ψ = 512/2025 := by
    rw [joint_formula 2 coefficients (gates I) coeff_ne pos neg, ratio, (means ψ).1, (means ψ).2,
      hsum, norm_smul, hv]
    norm_num [norm_div]
  have hp : passProbability 2 coefficients (gates I) ψ = 873/2025 := by
    rw [pass_formula 2 (by decide) coefficients (gates I) unitary coeff_ne pos neg ψ]
    norm_num [weights.1, weights.2, (means ψ).1, (means ψ).2, hv, norm_smul, norm_div]
  have hp₀ : 0 < passProbability 2 coefficients (gates I) ψ := by rw [hp]; norm_num
  have ha : additionFailure 2 coefficients (gates I) ψ = 1152/2025 := by
    rw [addition_complement 2 coefficients (gates I) unitary coeff_ne pos neg ψ hψ, hp]
    norm_num
  refine ⟨hj, hp, ?_, ha, ?_⟩
  · rw [conditional_eq_ratio _ _ _ _ hp₀, hj, hp]
    norm_num
  rw [failure_split, ha, hj]
  norm_num

/-- On a one-qubit zero input the strict inequality in the joint bound
holds, while the conditional reading of Eq. (9) fails. The conditioning
event has positive mass and the selected state is normalized. -/
theorem conditional_counterexample :
    let ψ : QState (Fin 2) := Ket 0
    let U := gates (Fin 2)
    let κ := paperKappa coefficients
    let out := cwOutputCorrected 2 coefficients U ψ
    Normalized out ∧
    0 < passProbability 2 coefficients U ψ ∧
    Normalized (PostMeasure out (additionsPassed 2 coefficients ×ˢ Finset.univ)) ∧
    jointProbability 2 coefficients U ψ < 4 * κ / (κ + 1)^2 ∧
    4 * κ / (κ + 1)^2 < conditionalProbability 2 coefficients U ψ ∧
    4 * κ / (κ + 1)^2 < 1/2 ∧
    1/2 < conditionalProbability 2 coefficients U ψ := by
  intro ψ U κ out
  have hψ : Normalized ψ := normalized_ket _
  obtain ⟨hj, hp, hc, _, _⟩ := probabilities ψ hψ
  have hp₀ : 0 < passProbability 2 coefficients U ψ := hp.symm ▸ (by norm_num : (0:ℝ) < 873/2025)
  have hn : Normalized out :=
    normalized_applyGate (cwProtocolCorrected_unitary 2 coefficients U unitary coeff_ne pos neg)
      (normalized_tensorState (normalized_ket _) hψ)
  refine ⟨hn, hp₀, normalized_postMeasure hp₀, ?_⟩
  dsimp only [κ, U]
  rw [hj, ratio, hc]
  norm_num

end ThreeTerms

end Qatlib.Papers.HamLCUSim12.Multiproduct.Theorem3Signed.Readout
