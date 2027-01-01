/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Pauli.Operator
public import Qatlib.Papers.QAOACSP16.MainResults.Uniform.Every
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transferring the weight assumptions to classical coefficients

The random weights are centered and have magnitude between a
and B, with a positive. A k-local term loses at most the factor
3 to the power k/2 in magnitude.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Pauli

open Readout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- Worst-case second moment after the product state encoding. -/
def floor (k : ℕ) (a : ℝ) := (a * radius^k)^2

/-- Positive normalized second moment at a fixed coefficient scale. -/
def level (k : ℕ) (a B : ℝ) := floor k a / (2*B)^2

/-- Coefficient in the negative product state energy bound. -/
def factor (k : ℕ) (a B : ℝ) := 2*B * Uniform.coefficient (2*k) (level k a B)

/-- Uniform positivity of the encoded second moment floor. -/
theorem floor_pos (k : ℕ) {a : ℝ} (ha : 0 < a) : 0 < floor k a := by
  have := radius_pos.1
  unfold floor
  positivity

/-- At fixed k,a,B the gain coefficient is independent of degree and size. -/
theorem factor_pos (k : ℕ) {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    0 < factor k a B :=
  mul_pos (by positivity) (Uniform.positive _ _ (div_pos (floor_pos _ ha) (by positivity)))

namespace Model

variable {V P : Type} [Fintype V] [Fintype P] {m k : ℕ} {a B : ℝ} (H : Model V P m)

/-- The encoded weights have the required zero means. -/
theorem centered (hc : ∀ i, (H.law i).expect (H.weight i) = 0) : H.drive.centered := by
  intro i
  simp only [drive,FinDist.expect,← mul_assoc,mul_neg,← Finset.sum_mul,Finset.sum_neg_distrib]
  change -(H.law i).expect (H.weight i) * _ = 0
  rw [hc,neg_zero,zero_mul]

/-- Attenuation preserves the upper magnitude bound. -/
theorem bounded (hb : ∀ i p, |H.weight i p| ≤ B) (i : Fin m) (p : P) :
    |H.drive.amplitude i p| ≤ B := by
  rw [drive,abs_mul,abs_neg,abs_of_nonneg (pow_nonneg radius_pos.1.le _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ radius_pos.1.le radius_pos.2.le)).trans
    (hb i p)

/-- Each occupied word contributes the same positive lower bound
on its second moment, regardless of orientation. -/
theorem mass_lower (ha : 0 < a) (hw : ∀ i p, a ≤ |H.weight i p|)
    (hk : ∀ i, (sites (H.symbol i)).card ≤ k) :
    floor k a * m ≤ Generalized.mass H.drive := by
  have hi (i : Fin m) (p : P) : floor k a ≤ H.drive.amplitude i p ^ 2 := by
    rw [← sq_abs (H.drive.amplitude i p),drive,abs_mul,abs_neg,
      abs_of_nonneg (pow_nonneg radius_pos.1.le _)]
    exact pow_le_pow_left₀ (mul_nonneg ha.le (pow_nonneg radius_pos.1.le _))
      (mul_le_mul (hw i p) (pow_le_pow_of_le_one radius_pos.1.le radius_pos.2.le (hk i))
        (pow_nonneg radius_pos.1.le _) (abs_nonneg _)) _
  have he (i : Fin m) : floor k a ≤ H.drive.second i := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun p _ =>
      mul_le_mul_of_nonneg_left (hi i p) ((H.law i).nonneg p)
    rw [← Finset.sum_mul,(H.law i).sum_one,one_mul] at h
    exact h
  exact le_trans (le_of_eq (by simp [mul_comm] : floor k a * (m:ℝ) =
    ∑ _i : Fin m, floor k a)) (Finset.sum_le_sum fun i _ => he i)

end Model

end Qatlib.Papers.QAOACSP16.MainResults.Pauli
