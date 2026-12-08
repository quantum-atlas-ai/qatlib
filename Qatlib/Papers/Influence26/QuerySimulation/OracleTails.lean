/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic

/-! # Almost-sure error-fraction bound for a random bit oracle

A measurable error event for each fixed input, of probability at most (n+1)⁻³,
leads to an eventual error fraction below (n+1)⁻¹ on almost every oracle.
The quantification over all enumerated procedures is simultaneous. No
independence between error events or between input lengths is needed.
-/
@[expose] public section
namespace Qatlib.Papers.Influence26.OracleSimulation
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section

/-- Independent fair oracle answers indexed by all finite bit strings. -/
def randomBitOracleLaw : Measure (List Bool → Bool) :=
  Measure.infinitePi (fun _ : List Bool => uniformOn (Set.univ : Set Bool))

/-- A finite set of failure tables has exactly its uniform counting mass under restriction
of a single infinite fair bit oracle, including an empty set of addresses. -/
theorem finite_failure_cylinder (s : Finset (List Bool)) (bad : Finset (s → Bool)) :
    randomBitOracleLaw (cylinder s (bad : Set (s → Bool))) =
      (bad.card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ s.card := by
  classical
  unfold randomBitOracleLaw
  rw [Measure.infinitePi_cylinder _ bad.finite_toSet.measurableSet]
  have uniform : Measure.pi (fun _ : s => uniformOn (Set.univ : Set Bool)) =
      uniformOn (Set.univ : Set (s → Bool)) := by
    simpa only [Set.pi_univ] using (uniformOn_pi (f := fun _ : s => (Set.univ : Set Bool))).symm
  rw [uniform, uniformOn_univ, Measure.count_apply_finset]
  simp

/-- Fraction of all n-bit inputs exhibiting the specified error on one fixed oracle. -/
def oracleErrorFraction {Ω : Type*} (n : ℕ) (bad : (Fin n → Bool) → Set Ω) (ω : Ω) : ℝ≥0∞ :=
  ((Fintype.card (Fin n → Bool) : ℝ≥0∞))⁻¹ *
    ∑ x : Fin n → Bool, (bad x).indicator (fun _ : Ω => (1:ℝ≥0∞)) ω

/-- Averaging the failure indicator over all inputs preserves a common upper bound on
each input's failure probability, for any oracle law. -/
theorem integral_oracle_error_fraction_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (bad : (Fin n → Bool) → Set Ω) (hbad : ∀ x, MeasurableSet (bad x))
    {bound : ℝ≥0∞} (hbound : ∀ x, μ (bad x) ≤ bound) :
    ∫⁻ ω, oracleErrorFraction n bad ω ∂μ ≤ bound := by
  classical
  let c : ℝ≥0∞ := Fintype.card (Fin n → Bool)
  have h0 : c ≠ 0 := by dsimp [c]; simp
  have hinf : c ≠ ∞ := by dsimp [c]; simp
  have part (x : Fin n → Bool) :
      Measurable ((bad x).indicator (fun _ : Ω => (1:ℝ≥0∞))) :=
    measurable_const.indicator (hbad x)
  have sumMeas := Finset.measurable_fun_sum (Finset.univ : Finset (Fin n → Bool))
    (fun x _ => part x)
  unfold oracleErrorFraction
  rw [lintegral_const_mul _ sumMeas, lintegral_finsetSum _ (fun x _ => part x)]
  calc
    _ = c⁻¹ * ∑ x : Fin n → Bool, μ (bad x) := by
      congr 1
      exact Finset.sum_congr rfl fun x _ => lintegral_indicator_one (hbad x)
    _ ≤ c⁻¹ * ∑ _x : Fin n → Bool, bound :=
      mul_le_mul_right (Finset.sum_le_sum fun x _ => hbound x) _
    _ = bound := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change c⁻¹ * (c * bound) = bound
      rw [← mul_assoc, ENNReal.inv_mul_cancel h0 hinf, one_mul]

/-- Lengthwise inverse-cubic per-input failure yields inverse-linear eventual error
fractions, almost surely for every procedure in a countable enumeration at once. This
is the probabilistic step of the random-oracle implication in Aaronson–Ambainis. -/
theorem random_oracle_eventual_error_fractions
    (bad : ℕ → (n : ℕ) → (Fin n → Bool) → Set (List Bool → Bool))
    (meas : ∀ m n x, MeasurableSet (bad m n x))
    (estimate : ∀ m n x, randomBitOracleLaw (bad m n x) ≤
      ENNReal.ofReal (1 / ((n:ℝ)+1)^3)) :
    ∀ᵐ ω ∂randomBitOracleLaw, ∀ m, ∀ᶠ n in atTop,
      oracleErrorFraction n (bad m n) ω < ENNReal.ofReal (1 / ((n:ℝ)+1)) := by
  classical
  apply ae_all_iff.2
  intro m
  let threshold := fun n : ℕ => ENNReal.ofReal (1 / ((n:ℝ)+1))
  let exceptional := fun n : ℕ => {ω | threshold n ≤ oracleErrorFraction n (bad m n) ω}
  have small (n : ℕ) : randomBitOracleLaw (exceptional n) ≤
      ENNReal.ofReal (1 / ((n:ℝ)+1)^2) := by
    have part (x : Fin n → Bool) :
        Measurable ((bad m n x).indicator (fun _ : List Bool → Bool => (1:ℝ≥0∞))) :=
      measurable_const.indicator (meas m n x)
    have hm : Measurable (oracleErrorFraction n (bad m n)) :=
      measurable_const.mul (Finset.measurable_fun_sum _ fun x _ => part x)
    have hepos : 0 < (1 / ((n:ℝ)+1)) := by positivity
    have markov := meas_ge_le_lintegral_div (μ := randomBitOracleLaw) hm.aemeasurable
      (ε := threshold n) (ENNReal.ofReal_pos.mpr hepos).ne' ENNReal.ofReal_ne_top
    apply markov.trans
    calc
      _ ≤ ENNReal.ofReal (1 / ((n:ℝ)+1)^3) / threshold n :=
        ENNReal.div_le_div_right (integral_oracle_error_fraction_le _ n _ (meas m n)
          (estimate m n)) _
      _ = _ := by
        dsimp [threshold]
        rw [← ENNReal.ofReal_div_of_pos hepos]
        congr 1
        have hnpos : 0 < (n:ℝ)+1 := by positivity
        field_simp [hnpos.ne']
  have hs : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have upper : (∑' n : ℕ, ENNReal.ofReal (1 / ((n:ℝ)+1)^2)) < ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n : ℕ => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  have finite : (∑' n, randomBitOracleLaw (exceptional n)) ≠ ∞ :=
    (lt_of_le_of_lt (ENNReal.tsum_le_tsum small) upper).ne
  filter_upwards [ae_eventually_notMem finite] with ω hω
  filter_upwards [hω] with n hn
  exact lt_of_not_ge hn

/-- Finite table counts alone suffice for the simultaneous eventual error estimate
on the infinite oracle. The finite address set may depend on the machine and input. -/
theorem eventual_fraction_of_finite_failure_counts
    (addresses : ℕ → (n : ℕ) → (Fin n → Bool) → Finset (List Bool))
    (bad : (m n : ℕ) → (x : Fin n → Bool) → Finset (addresses m n x → Bool))
    (counts : ∀ m n x, ((bad m n x).card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (addresses m n x).card ≤
      ENNReal.ofReal (1 / ((n:ℝ)+1)^3)) :
    ∀ᵐ ω ∂randomBitOracleLaw, ∀ m, ∀ᶠ n in atTop,
      oracleErrorFraction n (fun x => cylinder (addresses m n x)
        (bad m n x : Set (addresses m n x → Bool))) ω < ENNReal.ofReal (1 / ((n:ℝ)+1)) := by
  apply random_oracle_eventual_error_fractions
  · intro m n x
    exact MeasurableSet.cylinder _ (bad m n x).finite_toSet.measurableSet
  · intro m n x
    rw [finite_failure_cylinder]
    exact counts m n x

end
end Qatlib.Papers.Influence26.OracleSimulation
