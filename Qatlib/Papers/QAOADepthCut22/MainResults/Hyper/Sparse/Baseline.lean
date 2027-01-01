/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Measured
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A lower bound for the original score from the tree value

Each exceptional center costs at most one unit of score. There is no
factor from the number of fresh sites.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Circuit Regular Sampling

namespace Kit

variable {V E W F : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F] {k D p : ℕ}
variable (K : Kit V E W F k D p) (H : E → Finset V) (J : E → Bool)
variable (β γ : Fin p → ℝ)

/-- A common threshold between zero and one that is attained at all
good centers gives a total mean bound with one unit of slack per fault. -/
theorem baseline [NeZero k] (hu : uniform H k) (hd : capped H D) (hD : 0 < D)
    {c : ℝ} (hc : c ≤ 1) (h : c ≤ target k D (finiteValue k β γ D).re) :
    c * Fintype.card E - (faults H p).card ≤ K.mean H J β γ := by
  let Y (e : E) := ∑ x, K.law H J β γ x *
    reward (K.graph H) (K.signs J) (K.labels e) x
  have each (e : E) : c - (if e ∈ faults H p then 1 else 0) ≤ Y e := by
    by_cases he : e ∈ faults H p
    · rw [ite_eq_left he]
      exact (sub_nonpos.mpr hc).trans (Finset.sum_nonneg fun x _ =>
        mul_nonneg (probability_nonneg _ _ _ x) (reward_unit _ _ _ x).1)
    · rw [ite_eq_right he,sub_zero]
      exact h.trans_eq (K.old_mean H J β γ hu hd hD e (not_fault he)).symm
  have hm : K.mean H J β γ = ∑ e, Y e := by
    simp only [mean,K.tally_eq,Finset.mul_sum]
    exact Finset.sum_comm
  have hs := Finset.sum_le_sum (s := Finset.univ) fun e _ => each e
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter] at hs
  rwa [hm,mul_comm]

end Kit

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
