/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Spectrum.SpectralForms.Inertia.SymmetricCongruence
public import Qatlib.Foundations.Operator.Spectrum.SpectralForms.Inertia.TraceOfOnePositive
public import Qatlib.Papers.AdversarySrch07.MainResults.ComparisonFactor
public import Qatlib.Papers.AdversarySrch07.MainResults.ComparisonNorm

@[expose] public section

/-!
# Inertia and trace norm of the ordered-search comparison matrix

[ChildsLee2008], Lemma 6, p. 11, uses a symmetric matrix made from the two triangular
parts of an outer product. Strict inequalities between consecutive positive ratios
give its inertia by congruence. Its positive trace then converts the Euclidean
operator-norm bounds into the stated two-sided trace-norm bounds.
-/

set_option autoImplicit false

open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Papers.AdversarySrch07.MainResults.TraceNorm
open Qatlib.Foundations.SpectralForms.Inertia

namespace Qatlib.Papers.AdversarySrch07.MainResults

/-- The comparison matrix has exactly one positive eigenvalue and all remaining
eigenvalues are negative. Its symmetric trace norm lies between the two bounds
in [ChildsLee2008], Lemma 6. -/
theorem comparison_inertia_trace_bounds {m : ℕ} (v w : Fin (m+1) → ℝ)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hr : ∀ i : Fin m, w i.castSucc / w i.succ < v i.castSucc / v i.succ) :
    let M := lemmaSixMatrix v w
    let hM := lemmaSixMatrix_isHermitian v w
    {i | 0 < hM.eigenvalues i}.ncard = 1 ∧ {i | hM.eigenvalues i < 0}.ncard = m ∧
      2 * (l2norm v * l2norm w) - (∑ i, v i * w i) ≤ symTraceNorm M hM ∧
      symTraceNorm M hM ≤ 2 * (l2norm v * l2norm w) + ∑ i, v i * w i := by
  classical
  let M := lemmaSixMatrix v w
  have hM := lemmaSixMatrix_isHermitian v w
  obtain ⟨L,d,hfac,hL,hd0,hd⟩ := lemma_six_congruence m v w hv hw hr
  have signs := eigenvalue_sign_counts_of_congruence hM hL hfac
  have dpos : {i | 0 < d i} = ({0} : Set (Fin (m+1))) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hd0
    · simpa using (hd j).not_gt
  have dneg : {i | d i < 0} = ({0} : Set (Fin (m+1)))ᶜ := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hd0.not_gt
    · simpa using hd j
  have npos : {i | 0 < hM.eigenvalues i}.ncard = 1 := by simpa [dpos] using signs.1
  have nneg : {i | hM.eigenvalues i < 0}.ncard = m := by
    rw [signs.2, dneg]
    simp
  have htrace : M.trace = ∑ i, v i * w i := by
    simpa [M, Matrix.trace, Matrix.diag_apply] using trace_lemmaSix v w
  have ht : 0 ≤ M.trace := htrace ▸ Finset.sum_nonneg (fun i _ => (mul_pos (hv i) (hw i)).le)
  have eq := sum_abs_eigenvalues_add_trace_of_one_positive hM ht npos
  change symTraceNorm M hM + M.trace = 2 * ‖M‖ at eq
  rw [htrace] at eq
  have bounds := ComparisonNorm.lemma_six_l2_opNorm_bounds v w hv hw hr
  change l2norm v * l2norm w ≤ ‖M‖ ∧ ‖M‖ ≤ l2norm v * l2norm w + ∑ i, v i * w i at bounds
  exact ⟨npos, nneg, by linarith [bounds.1], by linarith [bounds.2]⟩

end Qatlib.Papers.AdversarySrch07.MainResults
