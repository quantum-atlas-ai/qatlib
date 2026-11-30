/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp

/-!
# Evolution under the average of commuting Hadamard projectors

[MandeShao2025QInspired], Proposition 17 of the
[fixed preprint](https://arxiv.org/pdf/2402.15686v3), uses an average of local
projectors `(1 - Hⱼ)/2`. At time `nπ`, each projector contributes the
reflection `1 - 2Pⱼ`. Commutation turns evolution under the average into
the ordered product of these reflections.
-/

@[expose] public section

namespace Qatlib.Papers.QInspired25

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
/-- All positive powers of an idempotent are equal to the idempotent. -/
private theorem pow_succ_of_mul_self {P : A} (hP : P * P = P) (n : ℕ) : P ^ (n + 1) = P := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, hP]

/-- Exponentiating a scalar multiple of an idempotent acts by a scalar exponential on its range. -/
theorem exp_smul_idempotent (z : ℂ) {P : A} (hP : P * P = P) :
    NormedSpace.exp (z • P) = 1 + (Complex.exp z - 1) • P := by
  have hA := NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • P)
  have hC := NormedSpace.expSeries_summable' (𝕂 := ℂ) z
  have hShift : Summable (fun n : ℕ => ((n + 1).factorial : ℂ)⁻¹ * z ^ (n + 1)) := by
    simpa only [smul_eq_mul] using (summable_nat_add_iff 1).2 hC
  calc
    NormedSpace.exp (z • P) =
        1 + ∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹ * z ^ (n + 1)) • P := by
      rw [← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • P)).tsum_eq,
        hA.tsum_eq_zero_add]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, smul_pow,
        pow_succ_of_mul_self hP, smul_smul]
    _ = 1 + (Complex.exp z - 1) • P := by
      rw [hShift.tsum_smul_const, Complex.exp_eq_exp_ℂ,
        ← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).tsum_eq,
        hC.tsum_eq_zero_add]
      simp [smul_eq_mul]

/-- A phase of π on an idempotent gives its reflection. -/
theorem exp_pi_smul_idempotent {P : A} (hP : P * P = P) :
    NormedSpace.exp ((Real.pi * Complex.I : ℂ) • P) = 1 - (2 : ℂ) • P := by
  rw [exp_smul_idempotent _ hP, Complex.exp_pi_mul_I]
  have h : (-1 - 1 : ℂ) = -2 := by norm_num
  rw [h, neg_smul, sub_eq_add_neg]

/-- The Hamiltonian is the average of the local idempotents. -/
noncomputable def averageProjector (projectors : List A) : A :=
  ((projectors.length : ℂ)⁻¹) • projectors.sum

/-- Evolve under the average of the commuting local projectors for time `nπ`. -/
theorem exp_average_projector (projectors : List A) (hne : projectors ≠ [])
    (hcommute : projectors.Pairwise Commute)
    (hidem : ∀ P ∈ projectors, P * P = P) :
    NormedSpace.exp (((projectors.length : ℂ) * Real.pi * Complex.I) •
      averageProjector projectors) =
      (projectors.map fun P => 1 - (2 : ℂ) • P).prod := by
  have hn : (projectors.length : ℂ) ≠ 0 := by
    exact_mod_cast (show projectors.length ≠ 0 from
      fun h => hne (List.length_eq_zero_iff.mp h))
  have hscale : (projectors.length : ℂ) * Real.pi * Complex.I * (projectors.length : ℂ)⁻¹ =
      (Real.pi * Complex.I : ℂ) := by field_simp
  rw [averageProjector, smul_smul, hscale]
  clear hne hn hscale
  induction projectors with
  | nil => simp [NormedSpace.exp_zero]
  | cons P rest ih =>
    obtain ⟨hP, hrest⟩ := List.pairwise_cons.mp hcommute
    have hsum : Commute P rest.sum := Commute.list_sum_right P rest hP
    have hball (a : A) : a ∈ Metric.eball (0 : A) (NormedSpace.expSeries ℂ A).radius :=
      (NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _
    simp only [List.sum_cons, smul_add, List.map_cons, List.prod_cons]
    rw [NormedSpace.exp_add_of_commute_of_mem_ball
      ((hsum.smul_left (Real.pi * Complex.I : ℂ)).smul_right (Real.pi * Complex.I : ℂ))
      (hball _) (hball _),
      exp_pi_smul_idempotent (hidem P (List.mem_cons_self ..)),
      ih hrest (fun Q hQ => hidem Q (List.mem_cons_of_mem _ hQ))]

end Qatlib.Papers.QInspired25
