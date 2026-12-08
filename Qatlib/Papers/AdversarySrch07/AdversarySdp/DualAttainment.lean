/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.SignedWitness
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Attainment of the signed dual minimum

[ChildsLee2008], §4, p. 5, minimizes the trace of the sum of two positive
semidefinite multipliers. The trace caps the Euclidean operator norm of
each multiplier. A nonempty trace sublevel of the closed feasible set is
therefore compact, even though the full feasible set can be unbounded.
-/

public section
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdversarySrch07.AdversarySdp

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

private theorem psd_norm_le_trace {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (h : P.PosSemidef) :
    ‖P‖ ≤ P.trace := by
  have hd : P = h.1.eigenvectorUnitary.val * diagonal h.1.eigenvalues * star h.1.eigenvectorUnitary.val :=
    h.1.spectral_theorem
  have hnorm : ‖P‖ = ‖h.1.eigenvalues‖ := by
    conv_lhs => rw [hd]
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
  rw [hnorm, h.1.trace_eq_sum_eigenvalues]
  have nonneg (i : Fin n) := h.eigenvalues_nonneg i
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => nonneg i))).mpr
  intro i
  rw [Real.norm_of_nonneg (nonneg i)]
  exact Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)

private def diagonalLinear {n : ℕ} (i : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun P := diagSum P i
  map_add' A B := by simp [diagSum, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c A := by simp [diagSum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The feasible trace objectives of the signed dual program have a least member
at every positive size, without positing a numerical optimum. -/
theorem signed_dual_minimum {n : ℕ} (hn : 0 < n) :
    ∃ P Q : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef ∧ Q.PosSemidef ∧
      (∀ i < n, diagSum (P-Q) i = 1) ∧
      ∀ A B : Matrix (Fin n) (Fin n) ℝ, A.PosSemidef → B.PosSemidef →
        (∀ i < n, diagSum (A-B) i = 1) → (P+Q).trace ≤ (A+B).trace := by
  classical
  let F := fun t : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => (t.1+t.2).trace
  let D := {t : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ |
    t.1.PosSemidef ∧ t.2.PosSemidef ∧ ∀ i : Fin n, diagSum (t.1-t.2) i = 1}
  have hf : Continuous F :=
    (Matrix.traceLinearMap (Fin n) ℝ ℝ).continuous_of_finiteDimensional.comp (continuous_fst.add continuous_snd)
  have hc : IsClosed D := by
    refine ((Matrix.posSemidef_is_closed.preimage continuous_fst).inter
      ((Matrix.posSemidef_is_closed.preimage continuous_snd).inter ?_))
    change IsClosed {t : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ | ∀ i : Fin n, diagSum (t.1-t.2) i = 1}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_eq ((diagonalLinear i.val).continuous_of_finiteDimensional.comp
      (continuous_fst.sub continuous_snd)) continuous_const
  obtain ⟨P,Q,hP,hQ,_,_,hdiag,_⟩ := signed_dual_witness hn
  let T := D ∩ {t | F t ≤ F (P,Q)}
  have ht : IsCompact T := by
    refine (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℝ × _) (F (P,Q))).of_isClosed_subset
      (hc.inter (isClosed_le hf continuous_const)) ?_
    intro t h
    obtain ⟨⟨ha,hb,_⟩,hcap⟩ := h
    change (t.1+t.2).trace ≤ F (P,Q) at hcap
    rw [Matrix.trace_add] at hcap
    have h1 := psd_norm_le_trace ha
    have h2 := psd_norm_le_trace hb
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨by linarith [norm_nonneg t.2], by linarith [norm_nonneg t.1]⟩
  have hface : (P,Q) ∈ T := ⟨⟨hP,hQ,fun i => hdiag i i.isLt⟩,show F (P,Q) ≤ F (P,Q) from le_rfl⟩
  obtain ⟨t,hm,hmin⟩ := ht.exists_isMinOn ⟨_,hface⟩ hf.continuousOn
  refine ⟨t.1,t.2,hm.1.1,hm.1.2.1,fun i hi => hm.1.2.2 ⟨i,hi⟩,?_⟩
  intro A B hA hB hd
  change F t ≤ F (A,B)
  by_cases hb : F (A,B) ≤ F (P,Q)
  · exact hmin (show (A,B) ∈ T from ⟨⟨hA,hB,fun i => hd i i.isLt⟩,hb⟩)
  · exact le_trans (show F t ≤ F (P,Q) from hmin hface) (le_of_not_ge hb)

end Qatlib.Papers.AdversarySrch07.AdversarySdp
