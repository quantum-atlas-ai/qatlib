/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Porter–Thomas moments and collision entropy

[LiuEtAl2025Randomness], §III.2 and equation (III.33), uses the Porter–Thomas
frequency density `N exp(-N p)` on the positive half-line. Gamma integration
gives all its natural moments, as well as those of the size-biased density
for samples drawn from the quantum output. Multiplying the frequency second
moment by the output dimension yields the collision weight `2/N` and the
model collision entropy `n - 1` bits for `N = 2^n`.

The density is the paper's continuous model for the probability frequencies.
The calculation starts from that model.

[Fixed preprint](https://arxiv.org/html/2503.20498v1#S3.SS4)
-/

@[expose] public section

open MeasureTheory Set

namespace Qatlib.Papers.RandCertLiu25.MainResults

/-- The positive-half-line frequency density of equation (III.4). -/
noncomputable def porterThomasFrequencyDensity (N p : ℝ) : ℝ :=
  N * Real.exp (-(N * p))

/-- The order-`k` moment under the Porter–Thomas frequency density. -/
noncomputable def porterThomasFrequencyMoment (N : ℝ) (k : ℕ) : ℝ :=
  ∫ p : ℝ in Ioi 0, porterThomasFrequencyDensity N p * p ^ k

/-- The order-`k` moment under the size-biased sampling density of equation (III.7). -/
noncomputable def porterThomasSamplingMoment (N : ℝ) (k : ℕ) : ℝ :=
  ∫ p : ℝ in Ioi 0, (N * porterThomasFrequencyDensity N p * p) * p ^ k

/-- The Gamma integral at a positive integer shape and rate `N`. -/
private theorem gamma_integral_nat {N : ℝ} (hN : 0 < N) (k : ℕ) :
    (∫ p : ℝ in Ioi 0, p ^ k * Real.exp (-(N * p))) =
      (1 / N) ^ (k + 1) * (k.factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k : ℝ) + 1) (r := N) (by positivity) hN
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ] at h
  simp_rw [Real.rpow_natCast] at h
  exact h

/-- The `k`th frequency moment is `k! / N^k` for every natural `k`. -/
theorem porter_thomas_frequency_moment_eq {N : ℝ} (hN : 0 < N) (k : ℕ) :
    porterThomasFrequencyMoment N k = (k.factorial : ℝ) / N ^ k := by
  unfold porterThomasFrequencyMoment
  calc
    _ = N * (∫ p : ℝ in Ioi 0, p ^ k * Real.exp (-(N * p))) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro p _
      unfold porterThomasFrequencyDensity
      ring
    _ = _ := by
      rw [gamma_integral_nat hN, pow_succ, one_div, inv_pow]
      calc
        _ = (N * N⁻¹) * ((k.factorial : ℝ) * (N ^ k)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hN.ne', one_mul, div_eq_mul_inv]

/-- The `k`th size-biased sampling moment is `(k+1)! / N^k`. Taking `k=0`
gives the normalization of the sampling density. -/
theorem porter_thomas_sampling_moment_eq {N : ℝ} (hN : 0 < N) (k : ℕ) :
    porterThomasSamplingMoment N k = ((k + 1).factorial : ℝ) / N ^ k := by
  have hshift : porterThomasSamplingMoment N k = N * porterThomasFrequencyMoment N (k + 1) := by
    unfold porterThomasSamplingMoment porterThomasFrequencyMoment
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro p _
    change N * porterThomasFrequencyDensity N p * p * p ^ k =
      N * (porterThomasFrequencyDensity N p * p ^ (k + 1))
    rw [pow_succ]
    ring
  rw [hshift, porter_thomas_frequency_moment_eq hN, pow_succ,
    ← div_div, mul_div_cancel₀ _ hN.ne']

/-- The second frequency moment times the number of outputs equals the
collision weight `2/N` appearing inside the logarithm of equation (III.33). -/
theorem porter_thomas_collision_mass_eq {N : ℝ} (hN : 0 < N) :
    (∫ p : ℝ in Ioi 0, N * porterThomasFrequencyDensity N p * p ^ 2) = 2 / N := by
  have hfirst := porter_thomas_sampling_moment_eq hN 1
  simpa [porterThomasSamplingMoment, Nat.factorial, pow_two, mul_assoc] using hfirst

/-- Equation (III.33): at dimension `2^n`, the Porter–Thomas collision entropy
in base two is `n - 1`. -/
theorem porter_thomas_collision_entropy_eq (n : ℕ) :
    -Real.logb 2 (∫ p : ℝ in Ioi 0,
      (2 : ℝ) ^ n * porterThomasFrequencyDensity ((2 : ℝ) ^ n) p * p ^ 2) =
        (n : ℝ) - 1 := by
  rw [porter_thomas_collision_mass_eq (by positivity), Real.logb_div (by norm_num) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

end Qatlib.Papers.RandCertLiu25.MainResults
