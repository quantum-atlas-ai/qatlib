/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.PauliExperiment
public import Qatlib.Papers.QImagTime19.MainResults.Resource.TableError

@[expose] public section

/-!
# A finite preparation budget for one local QITE table

Use R fresh copies per Pauli label, including the redundant identity.
A sum of exact variances controls the expected squared trace error.
Markov's inequality then bounds failure probability. The calculation
charges preparations of the specified state. Preparing that input or
replaying a circuit prefix is a separate cost.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.SampleBudget

open Matrix
open LocalFilter LatticeSupport PauliTable RepeatedReadout PauliExperiment

variable {N : ℕ} (S : Finset (Fin N)) (ψ : State (Bits N)) {R : ℕ}

/-- One row of R signs for each of the local Pauli strings. -/
abbrev Record (R : ℕ) := Label S → Fin R → Bool

/-- Joint mass for separate measurements on independent preparations. -/
def weight (R : ℕ) : Record S R → ℝ :=
  probability (fun w => law (signal S ψ w) R)

theorem weight_nonneg (hψ : ‖ψ‖ = 1) (ω : Record S R) : 0 ≤ weight S ψ R ω :=
  nonneg (fun w => law_nonneg (signal_bound S ψ w hψ) R) ω

theorem weight_sum (R : ℕ) : ∑ ω, weight S ψ R ω = 1 :=
  normalized (fun w => law_sum (signal S ψ w) R)

/-- The estimated table uses just the observed signs. -/
def table (ω : Record S R) (w : Label S) : ℂ := average (ω w)

/-- Matrix supplied to the solver without a positivity projection. -/
def estimate (ω : Record S R) := reconstruct S (table S ω)

/-- Exact contribution of a single setting to the mean squared error. -/
theorem row (hR : 0 < R) (w : Label S) :
    (∑ ω, weight S ψ R ω * ‖table S ω w - moments S (marginal S ψ) w‖ ^ 2) =
      (1 - signal S ψ w ^ 2) / R := by
  have he (ω : Record S R) : ‖table S ω w - moments S (marginal S ψ) w‖ ^ 2 =
      (average (ω w) - signal S ψ w) ^ 2 := by
    have hm : (signal S ψ w : ℂ) = moments S (marginal S ψ) w := real_value _ _ _
    rw [table, ← hm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [he]
  exact (coordinate (p := fun a => law (signal S ψ a) R)
    (fun a => law_sum _ _) w (fun x => (average x - signal S ψ w) ^ 2)).trans
    (mse _ hR)

/-- Mean squared trace error, with no inverse spectral gap. -/
theorem expected (hψ : ‖ψ‖ = 1) (hR : 0 < R) :
    (∑ ω, weight S ψ R ω * traceDist (estimate S ω) (marginal S ψ) ^ 2) ≤
      4 ^ S.card / R := by
  calc
    _ ≤ ∑ ω, weight S ψ R ω * ∑ w, ‖table S ω w - moments S (marginal S ψ) w‖ ^ 2 :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (TableError.estimate _ _ _)
        (weight_nonneg S ψ hψ ω)
    _ = ∑ w, (1 - signal S ψ w ^ 2) / R := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => row S ψ hR w
    _ ≤ ∑ _w : Label S, (1 : ℝ) / R := Finset.sum_le_sum fun w _ =>
      div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, entries, nsmul_eq_mul]
      push_cast
      ring

/-- Failure probability at tolerance η, in the full trace convention. -/
def failure (R : ℕ) (η : ℝ) : ℝ :=
  ∑ ω, if η < traceDist (estimate S ω) (marginal S ψ) then weight S ψ R ω else 0

theorem tail (hψ : ‖ψ‖ = 1) (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    failure S ψ R η ≤ 4 ^ S.card / R / η ^ 2 := by
  rw [le_div_iff₀ (by positivity), failure, Finset.sum_mul]
  refine le_trans ?_ (expected S ψ hψ hR)
  refine Finset.sum_le_sum fun ω _ => ?_
  have hw := weight_nonneg S ψ hψ ω
  split
  next h => exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le h.le 2) hw
  next => rw [zero_mul]; positivity

/-- A uniform integral repetition count at a support ceiling q. -/
def repetitions (q : ℕ) (η δ : ℝ) : ℕ := ⌈(4 : ℝ) ^ q / (δ * η ^ 2)⌉₊

/-- One preparation is used per observed sign. -/
theorem copies (R : ℕ) : Fintype.card (Label S × Fin R) = 4 ^ S.card * R := by
  rw [Fintype.card_prod, entries, Fintype.card_fin]

/-- A sufficient number of fresh preparations to reach confidence
1−δ for any region of size at most q. -/
theorem confidence (hψ : ‖ψ‖ = 1) {q : ℕ} (hq : S.card ≤ q)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (h : repetitions q η δ ≤ R) :
    failure S ψ R η ≤ δ := by
  have hle := Nat.ceil_le.mp h
  have hr : 0 < R := Nat.lt_of_lt_of_le (Nat.ceil_pos.mpr (by positivity)) h
  refine (tail S ψ hψ hr hη).trans ?_
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity : (0 : ℝ) < R), mul_comm]
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hq).trans
    ((div_le_iff₀ (by positivity : (0 : ℝ) < δ * η ^ 2)).mp hle)

end Qatlib.Papers.QImagTime19.MainResults.Resource.SampleBudget
