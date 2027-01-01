/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Estimate.Leading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite selected-term performance

The gain is proportional to the second moment of the selected
coefficient. All auxiliary constants depend on the fixed arity
bound, with no dependence on either degree or number of clauses.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Estimate

open Readout

variable {V P : Type} [DecidableEq V] [Fintype P] {m D k : ℕ} {A : Drive V P m}
variable {u : Fin m} {γ : ℝ}

/-- After summing the mixer subsets the linear part retains
at least the given multiple of the second moment. -/
theorem total_lead (ha : A.bounded) (hd : A.degree (D+1)) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hs : D * γ^2 ≤ 1) (hT : (A.support u).card ≤ k) :
    gain k * (γ*A.second u) ≤ ∑ F ∈ (A.support u).powerset, lead A u k γ F := by
  obtain ⟨v,hv⟩ := A.active u
  let L := (A.support u).powerset
  let good := (1/2:ℝ)^k * Real.sin (2*angle k) * (γ*A.second u)
  let bad := Real.sin (2*angle k)^2 * (2*(γ*A.second u))
  have hv' : ({v} : Finset V) ∈ L := Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv)
  have hn := second_nonneg A u
  have ht := (mixer_bounds k).2.1
  have hg : 0 ≤ good := by unfold good;positivity
  have hb : 0 ≤ bad := by unfold bad;positivity
  have hcount : L.card ≤ 2^k := by
    rw [show L = (A.support u).powerset by rfl,Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) hT
  calc
    _ ≤ good - L.card * bad := budget hcount (mul_nonneg hγ hn)
    _ = ∑ F ∈ L, ((if F = {v} then good else 0) - bad) := by
      rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',ite_eq_left hv',
        Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun F hF => ?_
      by_cases h : F = {v}
      · subst F
        rw [ite_eq_left rfl]
        exact (sub_le_self _ hb).trans (one_positive ha hγ hγ' hd hs hT hv)
      rw [ite_eq_right h,zero_sub]
      by_cases hc : 2 ≤ F.card
      · exact many_cost ha hγ hγ' k u hc
      have ht' := Finset.mem_powerset.mp hF
      rcases Nat.eq_zero_or_pos F.card with he|he
      · have he' := Finset.card_eq_zero.mp he
        have hz : u ∉ A.crossed ∅ := by simp [Drive.crossed]
        simp only [he',lead,main,hz,and_false,ite_false,mul_zero,Complex.zero_re]
        exact neg_nonpos.mpr hb
      · obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp (show F.card = 1 by omega)
        exact (neg_nonpos.mpr hb).trans (hg.trans (one_positive ha hγ hγ' hd hs hT
          (Finset.singleton_subset_iff.mp ht')))

/-- Error constant for a measured monomial. -/
def error (k : ℕ) : ℝ := (2:ℝ)^k * (1+2*(k:ℝ))

/-- The constant is positive for every arity bound. -/
theorem error_pos (k : ℕ) : 0 < error k := by unfold error;positivity

variable [Fintype V] [DecidableEq P]

/-- At the single arity-dependent mixer angle, readout of the
selected term has a positive linear part with quadratic error. -/
theorem selected (ha : A.bounded) (hc : A.centered) (hd : A.degree (D+1))
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hs : D * γ^2 ≤ 1) (hT : (A.support u).card ≤ k) :
    gain k * (γ*A.second u) - error k * γ^2 ≤
      A.contribution u (A.amplitude u) γ (A.support u) (angle k) := by
  have hb (p : P) : |A.amplitude u p| ≤ 1 := (ha u p).trans (by norm_num)
  have h := (Complex.abs_re_le_norm _).trans
    (contribution_error ha hc hd hb (hc u) hγ hγ' hs hT (angle k))
  have hl := (abs_le.mp h).1
  rw [Complex.sub_re,Complex.ofReal_re,Complex.re_sum] at hl
  have ht := total_lead ha hd hγ hγ' hs hT
  unfold lead at ht
  unfold error
  linarith

end Qatlib.Papers.QAOACSP16.MainResults.Estimate
