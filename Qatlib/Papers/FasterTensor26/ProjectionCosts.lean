/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Particles.QuarticBosons.QuarticHamilton
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Detection and conditional resource factors

[Hastings2026Accelerating], Equations (8)–(9), Algorithms 2–4 and Sections V–VII.
The finite power relations take the leading cost scales as inputs. The density
estimate relative to an improved spectral edge is external.
-/

@[expose] public section

namespace Qatlib.Papers.FasterTensor26.ProjectionCosts

/-- Fraction of the finite spectrum at or above a prescribed energy. -/
noncomputable def spectralFraction {J : Type*} [Fintype J] (energy : J → ℝ) (cut : ℝ) : ℝ :=
  ((Finset.univ.filter fun j => cut ≤ energy j).card : ℝ) / Fintype.card J

/-- Equation (8), taking the noise expectation and reference edge as input. -/
def DensityBound (size bosons : ℝ) (meanFraction exponent : ℝ → ℝ) : Prop :=
  ∀ fraction, meanFraction fraction ≤ size ^ (-(exponent fraction * bosons))

/-- The two unnormalized Gaussian mixtures in Section II have orthogonal coefficient rows.
For independent unit-variance coordinates, this is the cancellation in their covariance. -/
theorem split_noise_orthogonal {ζ : ℝ} (hζ : ζ ≠ 0) : (1 : ℝ) * 1 + ζ * (-ζ⁻¹) = 0 := by
  rw [one_mul, mul_neg, mul_inv_cancel₀ hζ, add_neg_cancel]

/-- The binary output of Algorithm 2 from the norm squared of the filtered state. -/
noncomputable def classicalDetect (mass threshold : ℝ) : Bool := decide (threshold ≤ mass)

/-- Correct classical decisions when filtered planted and null masses straddle the cutoff. -/
theorem classical_detection {null planted threshold : ℝ}
    (hnull : null < threshold) (hplanted : threshold ≤ planted) :
    classicalDetect null threshold = false ∧ classicalDetect planted threshold = true := by
  simp [classicalDetect, not_le.mpr hnull, hplanted]

/-- If at most `trials` independent quantum preparations have per-trial acceptance `p`,
the probability that at least one accepts is at most `trials * p`. -/
theorem quantum_false_positive (trials : Nat) {p : ℝ} (nonneg : 0 ≤ p) (hle : p ≤ 1) :
    1 - (1 - p) ^ trials ≤ (trials : ℝ) * p := by
  induction trials with
  | zero => simp
  | succ trials ih =>
      have survival : 0 ≤ (1 - p) ^ trials := pow_nonneg (sub_nonneg.mpr hle) _
      have decay : (1 - p) ^ trials ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr hle) (by linarith)
      have accept := mul_le_mul_of_nonneg_right decay nonneg
      push_cast
      rw [pow_succ]
      nlinarith

/-- Leading classical sparse-projection cost at the new particle count. -/
noncomputable def classicalLeading (size bosons : ℝ) : ℝ := size ^ bosons

/-- Leading quantum repeated-trial cost from projected mass of order `N⁻ᵇᐟ²`. -/
noncomputable def trialLeading (size bosons : ℝ) : ℝ := size ^ (bosons / 2)

/-- Leading quantum cost when amplitude amplification takes the square root of trials. -/
noncomputable def amplifiedLeading (size bosons : ℝ) : ℝ := size ^ (bosons / 4)

/-- The classical cost equals the square of the unamplified quantum trial factor. -/
theorem trial_square {size : ℝ} (nonneg : 0 ≤ size) (bosons : ℝ) :
    trialLeading size bosons ^ 2 = classicalLeading size bosons := by
  unfold trialLeading classicalLeading
  rw [← Real.rpow_natCast, ← Real.rpow_mul nonneg]
  congr 1
  ring

/-- Amplification gives the fourth-root leading factor at the same particle count. -/
theorem amplified_fourth {size : ℝ} (nonneg : 0 ≤ size) (bosons : ℝ) :
    amplifiedLeading size bosons ^ 4 = classicalLeading size bosons := by
  unfold amplifiedLeading classicalLeading
  rw [← Real.rpow_natCast, ← Real.rpow_mul nonneg]
  congr 1
  ring

/-- Halving the new particle count relative to the old one squares the classical saving. -/
theorem classical_half_square {size : ℝ} (nonneg : 0 ≤ size) (oldBosons : ℝ) :
    classicalLeading size (oldBosons / 2) ^ 2 = classicalLeading size oldBosons :=
  trial_square nonneg oldBosons

/-- Under exact halving, the amplified quantum leading factor is the eighth root of the
original classical factor. -/
theorem amplified_eighth_old {size : ℝ} (nonneg : 0 ≤ size) (oldBosons : ℝ) :
    amplifiedLeading size (oldBosons / 2) ^ 8 = classicalLeading size oldBosons := by
  calc
    _ = (amplifiedLeading size (oldBosons / 2) ^ 4) ^ 2 := by rw [← pow_mul]
    _ = _ := by rw [amplified_fourth nonneg, classical_half_square nonneg]

end Qatlib.Papers.FasterTensor26.ProjectionCosts
