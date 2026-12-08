/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.DualBounds
public import Qatlib.Papers.AdversarySrch07.MainResults.ComparisonSpectrum
public import Qatlib.Papers.AdversarySrch07.MainResults.SourceSymmetry
public import Mathlib.Data.Fin.Rev

@[expose] public section

/-!
# A feasible signed dual point for circular ordered search

[ChildsLee2008], §6, pp. 11–12, pairs the central-binomial vector with its reversal.
Every upper diagonal of its symmetric comparison matrix sums to one. Its positive
and negative spectral parts give the two dual matrices in (D±). The resulting bound
uses a finite sum of squared coefficients for each positive input size.
-/

set_option autoImplicit false

open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Papers.AdversarySrch07.AdversarySdp
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults.TraceNorm
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound
open Qatlib.Papers.AdversarySrch07.MainResults.XiSequence
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Foundations.SpectralForms.Inertia

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

/-- The length-`n` central-binomial vector read in the opposite order. -/
noncomputable def reversedXi {n : ℕ} (i : Fin n) : ℝ := xi (n-1-i.val)

/-- The symmetric matrix with upper triangular entries `ξᵢ ξₙ₋₁₋ⱼ` at zero-based indices. -/
noncomputable def signedComparison (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  lemmaSixMatrix (fun i => xi i.val) reversedXi

/-- The two triangular parts give a real symmetric matrix. -/
theorem signed_comparison_isHermitian (n : ℕ) : (signedComparison n).IsHermitian :=
  lemmaSixMatrix_isHermitian (fun i : Fin n => xi i.val) reversedXi

/-- Every upper diagonal of the signed comparison matrix sums to one. -/
theorem signed_comparison_diagonal_sum {n i : ℕ} (hi : i < n) :
    diagSum (signedComparison n) i = 1 := by
  have hc := source_proposition_four (n - 1 - i)
  have hsize : n - 1 - i + 1 = n - i := by omega
  rw [hsize] at hc
  have entries (j : Fin (n-i)) :
      signedComparison n ⟨j.val, by omega⟩ ⟨j.val+i, by omega⟩ =
        xi j.val * xi (n-1-i-j.val) := by
    unfold signedComparison lemmaSixMatrix
    rw [ite_eq_left (by change j.val ≤ j.val+i; omega)]
    change xi j.val * xi (n-1-(j.val+i)) = _
    congr 2
    omega
  rw [diagSum]
  simp_rw [entries]
  rw [Fin.sum_univ_eq_sum_range (fun j => xi j * xi (n-1-i-j))]
  exact hc

private theorem comparison_dot {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, xi i.val * reversedXi i = 1 := by
  have hc := source_proposition_four (n - 1)
  rw [show n - 1 + 1 = n by omega] at hc
  change (∑ i : Fin n, xi i.val * xi (n - 1 - i.val)) = 1
  rw [Fin.sum_univ_eq_sum_range (fun i => xi i * xi (n-1-i))]
  exact hc

private theorem comparison_norm_product (n : ℕ) :
    l2norm (fun i : Fin n => xi i.val) * l2norm (reversedXi (n := n)) =
      ∑ i ∈ Finset.range n, xi i ^ 2 := by
  have hreversed (i : Fin n) : reversedXi i = xi i.rev.val := by
    unfold reversedXi
    congr 1
    change n-1-i.val = n-(i.val+1)
    omega
  have hr : (∑ i : Fin n, reversedXi i ^ 2) = ∑ i : Fin n, xi i.val ^ 2 := by
    simp_rw [hreversed]
    exact Equiv.sum_comp (Fin.revPerm (n := n)) (fun i : Fin n => xi i.val ^ 2)
  rw [l2norm, l2norm, hr, ← sq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  exact Fin.sum_univ_eq_sum_range (fun i => xi i ^ 2) n

/-- For the signed dual matrix, the symmetric trace norm is at most twice the
first `n` squared coefficients plus one. -/
theorem signed_comparison_trace_bound {n : ℕ} (hn : 0 < n) :
    symTraceNorm (signedComparison n) (signed_comparison_isHermitian n) ≤
      2 * (∑ i ∈ Finset.range n, xi i ^ 2) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hr (i : Fin m) :
      reversedXi i.castSucc / reversedXi i.succ < xi i.castSucc.val / xi i.succ.val :=
    xi_reverse_ratio_lt (n := m+1) (i := i.val) (by omega)
  have h := (comparison_inertia_trace_bounds
    (fun i : Fin (m+1) => xi i.val) reversedXi
    (fun i => xi_pos _) (fun i => xi_pos _) hr).2.2.2
  rw [comparison_norm_product, comparison_dot hn] at h
  exact h

/-- The two spectral parts realize (D±) with every required diagonal sum, and have
total trace at most the size-doubled coefficient sum plus one. -/
theorem signed_dual_witness {n : ℕ} (hn : 0 < n) :
    ∃ P Q : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef ∧ Q.PosSemidef ∧
      P - Q = signedComparison n ∧ P * Q = 0 ∧ (∀ i < n, diagSum (P-Q) i = 1) ∧
      (P + Q).trace ≤ 2 * (∑ i ∈ Finset.range n, xi i ^ 2) + 1 := by
  obtain ⟨P,Q,hP,hQ,hd,ht,horth⟩ := exists_psd_difference_trace
    (signed_comparison_isHermitian n)
  change P - Q = signedComparison n at hd
  refine ⟨P,Q,hP,hQ,hd,horth,?_,
    ht.le.trans (signed_comparison_trace_bound hn)⟩
  intro i hi
  rw [hd, signed_comparison_diagonal_sum hi]

/-- Every feasible signed Toeplitz weight vector obeys the bound obtained by inserting
the explicit dual witness into (P±)/(D±) weak duality. -/
theorem signed_objective_le_doubled_sum {n : ℕ} (hn : 0 < n) (γ : ℕ → ℝ)
    (hγ : ‖toeplitz n γ‖ ≤ 1) :
    objective n γ ≤ 2 * (∑ i ∈ Finset.range n, xi i ^ 2) + 1 := by
  obtain ⟨P,Q,hP,hQ,_,_,hd,ht⟩ := signed_dual_witness hn
  exact (signed_weak_duality hn hγ hP hQ hd).trans ht

end Qatlib.Papers.AdversarySrch07.AdversarySdp
