/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Semidefinite.MatrixWeights.WeightsCore
public import Qatlib.Papers.QSDPBinOpt19.MainResults.SourceMainResults
public import Mathlib.Basic.Sign.Basic
import Qatlib.Concepts.Dynamics.Thermal.GibbsMetropolis.RationalBath.ApproximateRationalGibbs

/-!
# Hamiltonian Updates and MaxQP separation

We prove the finite-round feasibility alternative in [BrandaoKuengFranca2022],
Theorem 2.1 and Lemma 3.1 ([arXiv v3](https://arxiv.org/abs/1909.04613v3)), using
noncommutative matrix-weights regret. Section 2.3's two MaxQP tests are verified
given accurate estimates of the objective and the diagonal. The acquisition and
cost of those estimates are outside the scope of these results.
-/

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixWeights.WeightsCore
open Qatlib.Papers.QSDPBinOpt19.MainResults (GibbsStateC huIterationBound ncard)
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

set_option autoImplicit false

namespace Qatlib.Papers.QSDPBinOpt19.MainResults

noncomputable section

variable {D : ℕ}

/-- Real trace pairing between an observable and a candidate state. -/
def tracePairing (P ρ : Operator D) : ℝ := (Matrix.trace (P * ρ)).re

/-- An accepting oracle certifies approximate feasibility. A rejecting oracle returns a
Hermitian spectral contraction separating the candidate from every exactly feasible state. -/
def IsSeparationOracle (oracle : Operator D → Option (Operator D))
    (feasible approximate : Operator D → Prop) (ε : ℝ) : Prop :=
  ∀ ρ, IsDensityOperator ρ →
    match oracle ρ with
    | none => approximate ρ
    | some P => P.IsHermitian ∧ ‖P‖ ≤ 1 ∧
        ∀ σ, feasible σ → ε / 2 ≤ tracePairing P ρ - tracePairing P σ

/-- Hamiltonian history from the zero matrix, using Algorithm 1's step size.
An accepted state has zero subsequent increment. -/
def hamiltonianAt (oracle : Operator D → Option (Operator D)) (ε : ℝ) : ℕ → Operator D
  | 0 => 0
  | t + 1 => let H := hamiltonianAt oracle ε t
      H + (ε / 16) • ((oracle (GibbsStateC H)).getD 0)

/-- The trace-normalized exponential at the given Hamiltonian Updates round. -/
def huIterate (oracle : Operator D → Option (Operator D)) (ε : ℝ) (t : ℕ) : Operator D :=
  GibbsStateC (hamiltonianAt oracle ε t)

/-- The loss used in the next update, extended by zero at acceptance. -/
private def queriedLoss (oracle : Operator D → Option (Operator D)) (ε : ℝ)
    (t : ℕ) : Operator D := (oracle (huIterate oracle ε t)).getD 0

/-- The recursive Hamiltonian is the step size times the sum of all preceding losses. -/
private theorem hamiltonian_eq_sum (oracle : Operator D → Option (Operator D))
    (ε : ℝ) (t : ℕ) :
    hamiltonianAt oracle ε t = (ε / 16) • ∑ s ∈ Finset.range t, queriedLoss oracle ε s := by
  induction t with
  | zero => simp [hamiltonianAt]
  | succ t ih =>
    change hamiltonianAt oracle ε t + (ε / 16) • queriedLoss oracle ε t = _
    rw [Finset.sum_range_succ, smul_add, ih]

/-- The two Gibbs definitions agree when the preceding queried losses are Hermitian. -/
private theorem hu_iterate_eq_mmw (oracle : Operator D → Option (Operator D))
    (ε : ℝ) (t : ℕ) (hD : 0 < D)
    (h : ∀ s < t, (queriedLoss oracle ε s).IsHermitian) :
    huIterate oracle ε t = mmwState D (queriedLoss oracle ε) (ε / 16) t := by
  rw [huIterate, hamiltonian_eq_sum, GibbsStateC, mmwState, mmwWeight, neg_smul]
  have hs : (∑ s ∈ Finset.range t, queriedLoss oracle ε s).IsHermitian :=
    isSelfAdjoint_sum _ (fun s hs => h s (Finset.mem_range.mp hs))
  let H : Operator D := -((ε / 16) • ∑ s ∈ Finset.range t, queriedLoss oracle ε s)
  have hH : H.IsHermitian :=
    (hs.smul (k := ε / 16) (by simp [IsSelfAdjoint])).neg
  exact congrArg (fun z : ℂ => z⁻¹ • NormedSpace.exp H) (mmw_exp_positive_trace D H hD hH).2.2

/-- Sound separation ensures that every Gibbs iterate is a density operator and every queried
loss is a Hermitian spectral contraction. -/
private theorem hu_iterate_valid {oracle : Operator D → Option (Operator D)}
    {feasible approximate : Operator D → Prop} {ε : ℝ} (hD : 0 < D)
    (hOracle : IsSeparationOracle oracle feasible approximate ε) (t : ℕ) :
    (huIterate oracle ε t = mmwState D (queriedLoss oracle ε) (ε / 16) t ∧
      IsDensityOperator (huIterate oracle ε t)) ∧
      (queriedLoss oracle ε t).IsHermitian ∧ ‖queriedLoss oracle ε t‖ ≤ 1 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have heq := hu_iterate_eq_mmw oracle ε t hD (fun s hs => (ih s hs).2.1)
    let M : ℕ → Operator D := fun s => if s < t then queriedLoss oracle ε s else 0
    have hM : ∀ s, (M s).IsHermitian := by
      intro s
      unfold M
      split_ifs with hs
      · exact (ih s hs).2.1
      · exact Matrix.isHermitian_zero
    have hsame : mmwState D M (ε / 16) t =
        mmwState D (queriedLoss oracle ε) (ε / 16) t := by
      have hsum : ∑ s ∈ Finset.range t, M s =
          ∑ s ∈ Finset.range t, queriedLoss oracle ε s := by
        exact Finset.sum_congr rfl fun s hs => ite_eq_left (Finset.mem_range.mp hs)
      simp only [mmwState, mmwWeight, hsum]
    have hd := (matrix_mw_actual_gibbs_iterates_density D M (ε / 16) t hD hM).2
    rw [hsame, ← heq] at hd
    refine ⟨⟨heq, hd⟩, ?_⟩
    have hcheck := hOracle _ hd
    unfold queriedLoss
    cases hor : oracle (huIterate oracle ε t) with
    | none => exact ⟨Matrix.isHermitian_zero, by simp⟩
    | some P =>
      rw [hor] at hcheck
      exact ⟨hcheck.1, hcheck.2.1⟩

/-- If a valid oracle rejects all rounds at the paper's horizon, the exact feasible set
contains no density operator (arXiv:1909.04613v3, Lemma 3.1). -/
theorem hu_timeout_infeasible {oracle : Operator D → Option (Operator D)}
    {feasible approximate : Operator D → Prop} {ε : ℝ} (hD : 0 < D)
    (hε : 0 < ε) (hεmax : ε ≤ 16) (hOracle : IsSeparationOracle oracle feasible approximate ε)
    (hreject : ∀ t < huIterationBound D ε, oracle (huIterate oracle ε t) ≠ none) :
    ¬ ∃ σ, IsDensityOperator σ ∧ feasible σ := by
  rintro ⟨σ, hσ, hfeas⟩
  let T := huIterationBound D ε
  have hη : 0 < ε / 16 := by positivity
  have hreg := matrix_mw_noncommuting_regret D T (queriedLoss oracle ε) (ε / 16) σ
    hD hη (by linarith) (fun t => (hu_iterate_valid hD hOracle t).2) hσ
  have hgap : ∀ t ∈ Finset.range T, ε / 2 ≤
      tracePairing (queriedLoss oracle ε t) (mmwState D (queriedLoss oracle ε) (ε / 16) t) -
        tracePairing (queriedLoss oracle ε t) σ := by
    intro t ht
    obtain ⟨⟨heq, hd⟩, -⟩ := hu_iterate_valid hD hOracle t
    rw [← heq]
    have hcheck := hOracle _ hd
    cases hor : oracle (huIterate oracle ε t) with
    | none => exact (hreject t (Finset.mem_range.mp ht) hor).elim
    | some P =>
      rw [hor] at hcheck
      simpa only [queriedLoss, hor, Option.getD_some] using hcheck.2.2 σ hfeas
  have hsum := Finset.sum_le_sum hgap
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_sub_distrib] at hsum
  unfold tracePairing at hsum
  have hbudget : 64 * Real.log (D : ℝ) / ε ^ 2 < (T : ℝ) := by
    unfold T huIterationBound
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hlog := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hbudget
  have hscaled := mul_le_mul_of_nonneg_left hsum hη.le
  have hnonneg : 0 ≤ (T : ℝ) * ε ^ 2 := by positivity
  nlinarith only [show (T : ℝ) * ε ^ 2 / 32 ≤ (ε / 16) *
      (∑ t ∈ Finset.range T, (Matrix.trace (queriedLoss oracle ε t *
        mmwState D (queriedLoss oracle ε) (ε / 16) t)).re -
        ∑ t ∈ Finset.range T, (Matrix.trace (queriedLoss oracle ε t * σ)).re) by
      convert hscaled using 1
      ring,
    hreg, hlog, hnonneg]

/-- By the paper's horizon, Hamiltonian Updates either finds an accepted density operator
or certifies infeasibility. The oracle's acceptance predicate supplies the required
approximate feasibility guarantee (arXiv:1909.04613v3, Theorem 2.1). -/
theorem hu_accepts_or_infeasible {oracle : Operator D → Option (Operator D)}
    {feasible approximate : Operator D → Prop} {ε : ℝ} (hD : 0 < D)
    (hε : 0 < ε) (hεmax : ε ≤ 16) (hOracle : IsSeparationOracle oracle feasible approximate ε) :
    (∃ t < huIterationBound D ε, oracle (huIterate oracle ε t) = none ∧
      IsDensityOperator (huIterate oracle ε t) ∧ approximate (huIterate oracle ε t)) ∨
      ¬ ∃ σ, IsDensityOperator σ ∧ feasible σ := by
  by_cases h : ∃ t < huIterationBound D ε, oracle (huIterate oracle ε t) = none
  · obtain ⟨t, ht, haccept⟩ := h
    have hd := (hu_iterate_valid hD hOracle t).1.2
    have hcheck := hOracle _ hd
    rw [haccept] at hcheck
    exact Or.inl ⟨t, ht, haccept, hd, hcheck⟩
  · exact Or.inr (hu_timeout_infeasible hD hε hεmax hOracle
      (fun t ht haccept => h ⟨t, ht, haccept⟩))

/-- The trace norm of the diagonal deviations from the uniform diagonal. The diagonal
entries of a density operator are real. -/
def diagonalDeviation (ρ : Operator D) : ℝ :=
  Matrix.traceNorm (Matrix.diagonal fun i => (((ρ i i).re - (ncard (Fin D))⁻¹ : ℝ) : ℂ))

/-- Section 2.3's halfspace test, with a target matrix already scaled to spectral norm at
most one. The returned separator is the negative of the scaled target. -/
def halfspaceOracle (A : Operator D) (target ε estimate : ℝ) : Option (Operator D) :=
  if target - 3 * ε / 4 ≤ estimate then none else some (-A)

/-- The halfspace test either certifies additive error at most ε, or returns a Hermitian
spectral contraction with margin at least ε/2 against the exact target halfspace. -/
theorem halfspace_oracle_spec (A ρ : Operator D) (target ε estimate : ℝ)
    (hA : A.IsHermitian) (hNorm : ‖A‖ ≤ 1) (hEst : |estimate - tracePairing A ρ| ≤ ε / 4) :
    match halfspaceOracle A target ε estimate with
    | none => target - ε ≤ tracePairing A ρ
    | some P => P.IsHermitian ∧ ‖P‖ ≤ 1 ∧
        ∀ σ, target ≤ tracePairing A σ → ε / 2 ≤ tracePairing P ρ - tracePairing P σ := by
  rw [abs_le] at hEst
  unfold halfspaceOracle
  split_ifs with h
  · linarith [hEst.2]
  · refine ⟨hA.neg, by simpa using hNorm, ?_⟩
    intro σ hσ
    simp only [tracePairing, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
    unfold tracePairing at hσ hEst
    linarith [hEst.1]

/-- Section 2.3's diagonal test, using the signs of the estimated deviations in Eq. (9). -/
def diagonalOracle (ε : ℝ) (estimate : Fin D → ℝ) : Option (Operator D) :=
  if (∑ i, |estimate i - (ncard (Fin D))⁻¹|) ≤ 3 * ε / 4 then none
  else some (Matrix.diagonal fun i =>
    ((SignType.sign (estimate i - (ncard (Fin D))⁻¹) : ℝ) : ℂ))

/-- The diagonal test either certifies trace-norm error at most ε, or returns a Hermitian
spectral contraction with margin at least ε/2 against every state with uniform diagonal. -/
theorem diagonal_oracle_spec (ρ : Operator D) (ε : ℝ) (estimate : Fin D → ℝ)
    (hEst : (∑ i, |estimate i - (ρ i i).re|) ≤ ε / 4) :
    match diagonalOracle ε estimate with
    | none => diagonalDeviation ρ ≤ ε
    | some P => P.IsHermitian ∧ ‖P‖ ≤ 1 ∧
        ∀ σ : Operator D, (∀ i, (σ i i).re = (ncard (Fin D))⁻¹) →
          ε / 2 ≤ tracePairing P ρ - tracePairing P σ := by
  let u := (ncard (Fin D))⁻¹
  let s : Fin D → ℝ := fun i => SignType.sign (estimate i - u)
  have hs (i : Fin D) : |s i| ≤ 1 := by
    unfold s
    rcases lt_trichotomy (estimate i - u) 0 with h | h | h <;> simp [h]
  unfold diagonalOracle
  change (match (if (∑ i, |estimate i - u|) ≤ 3 * ε / 4 then none
      else some (Matrix.diagonal fun i => (s i : ℂ))) with
    | none => _
    | some P => _)
  split_ifs with h
  · rw [diagonalDeviation, Qatlib.Concepts.GibbsMetropolis.RationalBath.real_diagonal_traceNorm]
    have htri : (∑ i, |(ρ i i).re - u|) ≤ ∑ i, (|estimate i - (ρ i i).re| +
        |estimate i - u|) := by
      apply Finset.sum_le_sum
      intro i _
      convert abs_sub_le (ρ i i).re (estimate i) u using 1
      rw [abs_sub_comm (ρ i i).re (estimate i)]
    rw [Finset.sum_add_distrib] at htri
    linarith
  · refine ⟨Matrix.isHermitian_diagonal_iff.mpr (fun i => by simp [IsSelfAdjoint]), ?_, ?_⟩
    · rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hs
    · intro σ hσ
      have hterm (i : Fin D) :
          |estimate i - u| - |estimate i - (ρ i i).re| ≤ s i * ((ρ i i).re - u) := by
        have hsgn : s i * (estimate i - u) = |estimate i - u| := sign_mul_self _
        have hprod := le_trans (le_abs_self (s i * (estimate i - (ρ i i).re)))
          (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hs i) :
            |s i * (estimate i - (ρ i i).re)| ≤ |estimate i - (ρ i i).re|)
        linarith only [hsgn, hprod]
      have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
      rw [Finset.sum_sub_distrib] at hsum
      simp only [tracePairing, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
        Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, hσ, ← Finset.sum_sub_distrib, ← mul_sub]
      linarith

/-- Runs the halfspace test before the diagonal test as in the MaxQP instance of Algorithm 1. -/
def maxqpOracle (A : Operator D) (target ε : ℝ) (estimateValue : Operator D → ℝ)
    (estimateDiag : Operator D → Fin D → ℝ) (ρ : Operator D) : Option (Operator D) :=
  (halfspaceOracle A target ε (estimateValue ρ)).or (diagonalOracle ε (estimateDiag ρ))

/-- Accurate objective and diagonal estimates deliver a valid oracle for the renormalized
MaxQP feasibility problem. Each estimate may depend on the queried density operator. -/
theorem maxqp_oracle_spec (A : Operator D) (target ε : ℝ) (estimateValue : Operator D → ℝ)
    (estimateDiag : Operator D → Fin D → ℝ) (hA : A.IsHermitian) (hNorm : ‖A‖ ≤ 1)
    (hValue : ∀ ρ, IsDensityOperator ρ → |estimateValue ρ - tracePairing A ρ| ≤ ε / 4)
    (hDiag : ∀ ρ, IsDensityOperator ρ →
      (∑ i, |estimateDiag ρ i - (ρ i i).re|) ≤ ε / 4) :
    IsSeparationOracle (maxqpOracle A target ε estimateValue estimateDiag)
      (fun σ => target ≤ tracePairing A σ ∧ ∀ i, (σ i i).re = (ncard (Fin D))⁻¹)
      (fun ρ => target - ε ≤ tracePairing A ρ ∧ diagonalDeviation ρ ≤ ε) ε := by
  intro ρ hρ
  have h1 := halfspace_oracle_spec A ρ target ε _ hA hNorm (hValue ρ hρ)
  have h2 := diagonal_oracle_spec ρ ε _ (hDiag ρ hρ)
  unfold maxqpOracle
  cases hhalf : halfspaceOracle A target ε (estimateValue ρ) with
  | some P =>
    rw [hhalf] at h1
    exact ⟨h1.1, h1.2.1, fun σ hσ => h1.2.2 σ hσ.1⟩
  | none =>
    rw [hhalf] at h1
    simp only [Option.none_or]
    cases hdiag : diagonalOracle ε (estimateDiag ρ) with
    | none =>
      rw [hdiag] at h2
      exact ⟨h1, h2⟩
    | some P =>
      rw [hdiag] at h2
      exact ⟨h2.1, h2.2.1, fun σ hσ => h2.2.2 σ hσ.2⟩

end
end Qatlib.Papers.QSDPBinOpt19.MainResults
