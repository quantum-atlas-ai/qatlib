/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A quantitative gain after paying the full finite spike

One neighboring edge pays more than the energy cost of filling the
node. This works uniformly in the one-bit bias, even when the mean
is exactly the location of the spike.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Coherent Finset Set
variable {m n : ℕ} {p d s : ℝ}

private theorem saving (hm : 0 < m) (hn : m ≤ n) (hp : p ∈ Ioo (0:ℝ) 1) :
    average (n-1) p (fun w => (trial m (w+1)-trial m w)^2) ≤
      1-15/64*mass (n-1) p (m-1) := by
  have h (w : ℕ) (hw : w ∈ range (n-1+1)) :
      mass (n-1) p w*(trial m (w+1)-trial m w)^2 ≤
      mass (n-1) p w - if w=m-1 then 15/64*mass (n-1) p (m-1) else 0 := by
    by_cases e : w=m-1
    · subst w
      rw [ite_eq_left rfl,at_spike hm]
      exact le_of_eq (by ring)
    · rw [ite_eq_right e,sub_zero]
      exact mul_le_of_le_one_right (mass_pos hp
        (Nat.le_of_lt_succ (mem_range.mp hw))).le (lipschitz _ _)
  apply (sum_le_sum h).trans_eq
  rw [sum_sub_distrib,total,sum_ite_eq',ite_eq_left (mem_range.mpr (by omega))]

/-- Keeping just one adjacent edge already yields a strict reduction
proportional to the binomial mass at the exceptional layer. -/
theorem form_bound (hm : 0 < m) (hn : m ≤ n) (hp : p ∈ Ioo (0:ℝ) 1) :
    form n p (trial m) ≤ (n:ℝ)*p*(1-p) - 15/64*(1-p)*m*mass n p m := by
  have h := occupied (n-1) (m-1) p
  have hn' : 1 ≤ n := by omega
  rw [Nat.sub_add_cancel hn',Nat.sub_add_cancel hm,Nat.cast_sub hm,Nat.cast_sub hn',
    Nat.cast_one,sub_add_cancel,sub_add_cancel] at h
  have hx := hp.1
  have hy := sub_pos.mpr hp.2
  apply (mul_le_mul_of_nonneg_left (saving hm hn hp)
    (by positivity : 0 ≤ (n:ℝ)*p*(1-p))).trans_eq
  linarith only [congrArg (fun z => (1-p)*z) h]

private theorem after_penalty (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1) :
    scale d s/16 ≤ scale d s*(15/64)*(1-bias d s)-3*s/64 := by
  have h := mul_le_mul_of_nonneg_left (bias_bounds hd hs).2 (scale_pos hd hs).le
  linarith only [h,scale_gt hd hs,scale_pos hd hs]

/-- The unperturbed displacement saving and the additional local
saving both contribute to the true ordered gap. -/
theorem gain (hm : 0 < m) (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1) :
    let p := bias d s
    let x := 4*(m:ℝ)*p-m
    scale d s*(x^2+(m:ℝ)*mass (4*m) p m/16) ≤
      spikeFieldGap (4*m) d s*(x^2+2*m) := by
  intro p x
  have hp : p ∈ Ioo (0:ℝ) 1 := interior hd hs
  have hm' : m ≤ 4*m := by omega
  have ht := trial_bound (show 0 < 4*m by omega) hd hs (trial m)
  have hu := mul_le_mul_of_nonneg_left (trial_size hm hp)
    (show 0 ≤ spikeFieldGap (4*m) d s from lowTwoGapD_nonneg _ _)
  refine le_trans ?_ (ht.trans hu)
  have hw : 4*m/4=m := by omega
  rw [hw,wall,ite_eq_left hw.symm,trial_norm hm',show trial m m = 1/8 by simp [trial]]
  have h₁ := mul_le_mul_of_nonneg_left (form_bound hm hm' hp) (scale_pos hd hs).le
  have hx := (mass_pos hp hm').le
  have h₂ := mul_le_mul_of_nonneg_right (after_penalty hd hs)
    (mul_nonneg (Nat.cast_nonneg m) hx)
  have h₃ := mul_nonneg (scale_pos hd hs).le hx
  unfold x p at *
  push_cast at h₁ ⊢
  linarith only [h₁,h₂,h₃]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
