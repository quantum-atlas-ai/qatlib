/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.Sharpness.DegreeOne
public import Qatlib.Papers.Influence26.InfluenceBound.Chain
public import Qatlib.Papers.Influence26.InfluenceBound.Bridge.PaperTheorems
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Endpoint variations of Chebyshev ridge functions

[Turturean2026], §§9.4–9.5, after Filmus–Hatami–Keller–Lifshitz. Every coordinate is
sensitive at the all-positive corner. The finite lower bound approaches twice the square
of the degree. The paper's best admissible row constant is left open.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.Sharpness

open scoped BigOperators Topology
open Filter Polynomial.Chebyshev
open InfluenceBound (HasDegreeLE flipSet)
open InfluenceBound.Bridge (dict)

/-- The linear mean of n signed coordinates in the convention false ↦ +1. -/
noncomputable def averageSign (n : ℕ) : InfluenceBound.Cube (Fin n) → ℝ :=
  signSum (fun _ => (1 : ℝ) / n)

/-- The average of signed coordinates stays in the interval [-1,1]. -/
theorem averageSign_abs_le_one {n : ℕ} (hn : 0 < n) (x : InfluenceBound.Cube (Fin n)) :
    |averageSign n x| ≤ 1 := by
  calc
    _ ≤ ∑ j : Fin n, |(1 : ℝ) / n * dict j x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, (1 : ℝ) / n := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / n)]
      exact mul_le_of_le_one_right (by positivity) (InfluenceBound.Bridge.dict_abs_le_one j x)
    _ = 1 := by
      have hn' : (n : ℝ) ≠ 0 := by positivity
      simp [nsmul_eq_mul, hn']

/-- At the positive corner the mean of a nonempty set of signs is one. -/
theorem averageSign_pos_corner {n : ℕ} (hn : 0 < n) :
    averageSign n (fun _ => false) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [averageSign, signSum, dict, nsmul_eq_mul, hn']

/-- Flipping one sign at the positive corner lowers the average by exactly two over n. -/
theorem averageSign_flip_corner {n : ℕ} (hn : 0 < n) (j : Fin n) :
    averageSign n (flipSet (fun _ => false) {j}) = 1 - 2 / n := by
  have h := signSum_sub_flip (fun _ : Fin n => (1 : ℝ) / n) j (fun _ => false)
  change averageSign n _ - averageSign n _ = _ at h
  rw [averageSign_pos_corner hn] at h
  simp [dict] at h
  rw [div_eq_mul_inv]
  linarith only [h]

/-- The Chebyshev polynomial of the coordinate mean, of degree d on the cube. -/
noncomputable def chebyshevRidge (n d : ℕ) (x : InfluenceBound.Cube (Fin n)) : ℝ :=
  (T ℝ (d : ℤ)).eval (averageSign n x)

/-- The ridge has Fourier degree at most d and takes values in the signed unit interval. -/
theorem chebyshevRidge_properties {n : ℕ} (hn : 0 < n) (d : ℕ) :
    HasDegreeLE (chebyshevRidge n d) d ∧ ∀ x, |chebyshevRidge n d x| ≤ 1 := by
  constructor
  · have h := InfluenceBound.Row.hasDegreeLE_polyEval (T ℝ (d : ℤ))
        (signSum_degree (fun _ : Fin n => (1 : ℝ) / n))
    have hdegree : (T ℝ (d : ℤ)).natDegree = d := by simp [natDegree_T]
    rw [hdegree] at h
    exact h
  · intro x
    exact abs_eval_T_real_le_one _ (averageSign_abs_le_one hn x)

/-- Every row at the positive corner pays for each neighboring value separately. -/
theorem chebyshevRidge_row_lower {n d : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (hrow : ∀ S : Finset (Fin n),
      |chebyshevRidge n d (fun _ => false) -
        chebyshevRidge n d (flipSet (fun _ => false) S)| ≤ ∑ j ∈ S, a j) :
    (n : ℝ) * (1 - (T ℝ (d : ℤ)).eval (1 - 2 / (n : ℝ))) ≤ ∑ j, a j := by
  calc
    _ = ∑ _j : Fin n, (1 - (T ℝ (d : ℤ)).eval (1 - 2 / (n : ℝ))) := by simp [nsmul_eq_mul, mul_sub]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      have h := hrow {j}
      simp only [chebyshevRidge, averageSign_pos_corner hn, averageSign_flip_corner hn,
        T_eval_one, Finset.sum_singleton] at h
      exact (le_abs_self _).trans h

/-- The finite lower bounds for the Chebyshev ridge converge to twice the endpoint derivative. -/
theorem chebyshevRidge_limit (d : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - (T ℝ (d : ℤ)).eval (1 - 2 / (n : ℝ))))
      atTop (𝓝 (2 * (d : ℝ)^2)) := by
  let q := T ℝ (d : ℤ)
  have hd : HasDerivAt (fun x : ℝ => q.eval x) ((d : ℝ)^2) 1 := by
    simpa [q, derivative_T_eval_one] using q.hasDerivAt 1
  have hseq : Tendsto (fun n : ℕ => 1 - (2 : ℝ) / n) atTop (𝓝[≠] (1 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      change (1 - 2 / (n : ℝ)) ≠ 1
      have : 0 < (2 : ℝ) / n := by positivity
      linarith
  have hs := (hd.tendsto_slope.comp hseq).const_mul (2 : ℝ)
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change 2 * slope (fun x : ℝ => q.eval x) 1 (1 - 2 / (n : ℝ)) = _
  have hne : (n : ℝ) ≠ 0 := by positivity
  rw [slope_def_field]
  dsimp only [q]
  rw [T_eval_one]
  have : (1 : ℝ) - 2 / n - 1 = -(2 / n) := by ring
  rw [this]
  have hscale (u : ℝ) : 2 * ((u - 1) / (-(2 / (n : ℝ)))) = (n : ℝ) * (1 - u) := by
    field_simp [hne]; ring
  exact hscale _

/-- A global candidate coefficient c for rows of bounded degree-d functions. -/
def AdmissibleRowConstant (c : ℝ) : Prop :=
  ∀ (n d : ℕ) (f : InfluenceBound.Cube (Fin n) → ℝ), (∀ x, |f x| ≤ 1) →
    HasDegreeLE f d → ∀ x, ∃ a : Fin n → ℝ, (∀ j, 0 ≤ a j) ∧
      (∑ j, a j) ≤ c * (d : ℝ)^2 ∧
      ∀ S : Finset (Fin n), |f x - f (flipSet x S)| ≤ ∑ j ∈ S, a j

/-- The established row theorem supplies π² as an admissible coefficient. -/
theorem pi_sq_admissible : AdmissibleRowConstant (Real.pi^2) := by
  intro n d f hb hdeg
  exact (InfluenceBound.Bridge.rowBoundPM_iff_printed.mp InfluenceBound.rowBoundPM)
    (Fin n) d f hb hdeg

/-- Every admissible coefficient is at least two, witnessed already by the one-bit dictator. -/
theorem two_le_admissible {c : ℝ} (hc : AdmissibleRowConstant c) : 2 ≤ c := by
  obtain ⟨a, _, hcost, hrow⟩ := hc 1 1 (dict (0 : Fin 1))
    (InfluenceBound.Bridge.dict_abs_le_one _) (InfluenceBound.Bridge.dict_hasDegreeLE_one _)
    (fun _ => false)
  have hl := hrow {(0 : Fin 1)}
  norm_num [dict, flipSet] at hl
  exact hl.trans (by simpa [Fin.sum_univ_one] using hcost)

end Qatlib.Papers.Influence26.Sharpness
