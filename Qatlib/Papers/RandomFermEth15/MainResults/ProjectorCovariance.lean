/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Moments.Variance

/-!
# Covariance of a real occupied-mode projection

[Magan2016], equations (12)–(13), express the one-body correlations of a Slater
state in a real orthonormal mode basis. The fixed trace and entrywise symmetry
hold for every such basis, independently of its probability law.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.RandomFermEth15.MainResults

variable {Ω : Type*} {n : ℕ}

/-- The entry of the occupied-mode correlation matrix in equation (12). -/
@[expose] noncomputable def occupiedCorrelation (modes : Ω → Matrix (Fin n) (Fin n) ℝ)
    (occupied : Finset (Fin n)) (i j : Fin n) (ω : Ω) : ℝ :=
  ∑ a ∈ occupied, modes ω i a * modes ω j a

/-- The occupied-mode matrix is real symmetric, sample by sample. -/
theorem occupied_correlation_symmetric (modes : Ω → Matrix (Fin n) (Fin n) ℝ)
    (occupied : Finset (Fin n)) (i j : Fin n) :
    occupiedCorrelation modes occupied i j = occupiedCorrelation modes occupied j i := by
  funext ω
  simp only [occupiedCorrelation]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem column_norm_sum (modes : Matrix (Fin n) (Fin n) ℝ)
    (horth : modes.transpose * modes = 1) (a : Fin n) :
    ∑ i : Fin n, modes i a * modes i a = 1 := by
  simpa [Matrix.mul_apply] using congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A a a) horth

/-- The trace is the number of occupied modes in every sample of an orthogonal basis. -/
theorem occupied_correlation_trace (modes : Ω → Matrix (Fin n) (Fin n) ℝ)
    (occupied : Finset (Fin n))
    (horth : ∀ ω, (modes ω).transpose * modes ω = 1) (ω : Ω) :
    ∑ i : Fin n, occupiedCorrelation modes occupied i i ω = (occupied.card : ℝ) := by
  simp only [occupiedCorrelation]
  rw [Finset.sum_comm]
  simp_rw [column_norm_sum (modes ω) (horth ω)]
  simp

private theorem mode_entry_norm_le_one (modes : Matrix (Fin n) (Fin n) ℝ)
    (horth : modes.transpose * modes = 1) (i a : Fin n) :
    ‖modes i a‖ ≤ 1 := by
  have hs : modes i a * modes i a ≤ ∑ j : Fin n, modes j a * modes j a :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (modes j a)) (Finset.mem_univ i)
  rw [column_norm_sum modes horth] at hs
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

variable [MeasurableSpace Ω]

/-- Every occupied-mode entry of a measurable random orthogonal basis is square integrable
under a finite measure. -/
theorem occupied_correlation_memLp (μ : Measure Ω) [IsFiniteMeasure μ]
    (modes : Ω → Matrix (Fin n) (Fin n) ℝ) (occupied : Finset (Fin n))
    (hmeas : ∀ i a, Measurable (fun ω => modes ω i a))
    (horth : ∀ ω, (modes ω).transpose * modes ω = 1) (i j : Fin n) :
    MemLp (occupiedCorrelation modes occupied i j) 2 μ := by
  have hentry : Measurable (occupiedCorrelation modes occupied i j) :=
    Finset.measurable_fun_sum _ fun a _ => (hmeas i a).mul (hmeas j a)
  apply MemLp.of_bound hentry.aestronglyMeasurable (occupied.card : ℝ)
  filter_upwards [] with ω
  calc
    ‖occupiedCorrelation modes occupied i j ω‖ ≤
        ∑ a ∈ occupied, ‖modes ω i a * modes ω j a‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ occupied, (1 : ℝ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (mode_entry_norm_le_one (modes ω) (horth ω) i a)).trans
        (mode_entry_norm_le_one (modes ω) (horth ω) j a)
    _ = (occupied.card : ℝ) := by simp

/-- Covariance against the transposed entry equals the entry variance for any probability
law of a measurable random orthogonal basis. -/
theorem covariance_transpose_eq_variance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (modes : Ω → Matrix (Fin n) (Fin n) ℝ) (occupied : Finset (Fin n))
    (hmeas : ∀ i a, Measurable (fun ω => modes ω i a))
    (horth : ∀ ω, (modes ω).transpose * modes ω = 1) (i j : Fin n) :
    cov[occupiedCorrelation modes occupied i j, occupiedCorrelation modes occupied j i; μ] =
      Var[occupiedCorrelation modes occupied i j; μ] := by
  rw [occupied_correlation_symmetric modes occupied j i]
  exact covariance_self
    (occupied_correlation_memLp μ modes occupied hmeas horth i j).aemeasurable

/-- Summing the diagonal-entry covariances gives the variance of the fixed trace, namely zero. -/
theorem diagonal_covariance_sum_eq_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    (modes : Ω → Matrix (Fin n) (Fin n) ℝ) (occupied : Finset (Fin n))
    (hmeas : ∀ i a, Measurable (fun ω => modes ω i a))
    (horth : ∀ ω, (modes ω).transpose * modes ω = 1) :
    ∑ i : Fin n, ∑ j : Fin n,
      cov[occupiedCorrelation modes occupied i i, occupiedCorrelation modes occupied j j; μ] = 0 := by
  rw [← covariance_fun_sum_fun_sum
    (fun i => occupied_correlation_memLp μ modes occupied hmeas horth i i)
    (fun j => occupied_correlation_memLp μ modes occupied hmeas horth j j)]
  simp_rw [occupied_correlation_trace modes occupied horth]
  exact covariance_const_left _

/-- The Kronecker-delta covariance on the right of the printed equation (13). -/
@[expose] noncomputable def printedCovariance (occupied : Finset (Fin n))
    (i j k l : Fin n) : ℝ :=
  if i = k ∧ j = l then (occupied.card : ℝ) / (n : ℝ)^2 else 0

/-- Summing the printed tensor over diagonal-entry pairs gives particle number divided
by the number of modes. -/
theorem printed_diagonal_covariance_sum (occupied : Finset (Fin n))
    (hn : n ≠ 0) :
    (∑ i : Fin n, ∑ j : Fin n, printedCovariance occupied i i j j) =
      (occupied.card : ℝ) / (n : ℝ) := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hrow (i : Fin n) :
      ∑ j : Fin n, printedCovariance occupied i i j j =
        (occupied.card : ℝ) / (n : ℝ)^2 := by
    simp [printedCovariance]
  simp_rw [hrow]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The printed diagonal-entry covariance sum is positive for a nonempty occupation. -/
theorem printed_diagonal_covariance_sum_pos (occupied : Finset (Fin n))
    (hoccupied : occupied.Nonempty) :
    0 < ∑ i : Fin n, ∑ j : Fin n, printedCovariance occupied i i j j := by
  have hcard : 0 < (occupied.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hoccupied
  obtain ⟨a, _ha⟩ := hoccupied
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  rw [printed_diagonal_covariance_sum occupied (Nat.ne_of_gt hn)]
  exact div_pos hcard (by exact_mod_cast hn)

/-- The printed covariance cannot hold for any nonempty occupation and any measurable
probability law on real orthogonal mode bases. -/
theorem printed_covariance_impossible (μ : Measure Ω) [IsProbabilityMeasure μ]
    (modes : Ω → Matrix (Fin n) (Fin n) ℝ) (occupied : Finset (Fin n))
    (hmeas : ∀ i a, Measurable (fun ω => modes ω i a))
    (horth : ∀ ω, (modes ω).transpose * modes ω = 1)
    (hoccupied : occupied.Nonempty) :
    ¬ ∀ i j k l,
      cov[occupiedCorrelation modes occupied i j, occupiedCorrelation modes occupied k l; μ] =
        printedCovariance occupied i j k l := by
  intro hprinted
  have hzero := diagonal_covariance_sum_eq_zero μ modes occupied hmeas horth
  simp_rw [hprinted] at hzero
  exact (ne_of_gt (printed_diagonal_covariance_sum_pos occupied hoccupied)) hzero

end Qatlib.Papers.RandomFermEth15.MainResults
