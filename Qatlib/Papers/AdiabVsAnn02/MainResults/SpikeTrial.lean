/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeSecond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The absolute first excitation with a filled node

In the case n = 4m the unperturbed centered excitation vanishes
on the exceptional layer when p = 1/4. The absolute distance from
the layer has the same base edge energy. Replacing its zero by
one eighth gives an explicit strict improvement.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Coherent Finset Set
variable {m n w : ℕ} {p : ℝ}

/-- A trial in comparison coordinates. Filling the single missing
amplitude gives a strict energy saving at the exact resonance. -/
def trial (m w : ℕ) : ℝ := if w=m then 1/8 else |(w:ℝ)-m|

/-- All neighboring differences have magnitude at most one. -/
theorem lipschitz (m w : ℕ) : (trial m (w+1)-trial m w)^2 ≤ 1 := by
  by_cases h : w=m
  · subst w
    norm_num [trial]
  by_cases h' : w+1=m
  · subst m
    norm_num [trial]
  rw [trial,trial,ite_eq_right h',ite_eq_right h,Nat.cast_succ]
  rcases lt_or_gt_of_ne h with h₁|h₁
  · have he : (w:ℝ)+1 ≤ m := by exact_mod_cast show w+1 ≤ m by omega
    rw [abs_of_nonpos (by linarith : (w:ℝ)+1-m ≤ 0),abs_of_nonpos (by linarith : (w:ℝ)-m ≤ 0)]
    exact le_of_eq (by ring)
  · have he : (m:ℝ) < w := by exact_mod_cast h₁
    rw [abs_of_nonneg (by linarith : 0 ≤ (w:ℝ)+1-m),abs_of_nonneg (by linarith : 0 ≤ (w:ℝ)-m)]
    exact le_of_eq (by ring)

/-- A selected edge entering the spike saves 15/64 of the unit
squared difference. The neighboring edge saves as much again. -/
theorem at_spike (hm : 0 < m) :
    (trial m (m-1+1)-trial m (m-1))^2 = 1-15/64 := by
  rw [Nat.sub_add_cancel hm,trial,trial,ite_eq_left rfl,ite_eq_right (by omega : m-1 ≠ m),
    Nat.cast_sub hm,Nat.cast_one,show (m:ℝ)-1-m = -1 by ring]
  norm_num

/-- Second moment of the shifted linear function, decomposed into
variance and squared displacement of the binomial mean. -/
theorem centered (n m : ℕ) (p : ℝ) :
    average n p (fun w => ((w:ℝ)-m)^2) =
      (n:ℝ)*p*(1-p)+((n:ℝ)*p-m)^2 := by
  have he (w : ℕ) : mass n p w*((w:ℝ)-m)^2 =
      mass n p w*(w*((w:ℝ)-1))+(1-2*m)*(mass n p w*w)+(m:ℝ)^2*mass n p w := by ring
  simp only [average,he,sum_add_distrib,← mul_sum,Coherent.first,second,total]
  ring

/-- Exact squared norm of the filled trial. -/
theorem trial_norm (hm : m ≤ n) (p : ℝ) :
    average n p (fun w => trial m w^2) =
      (n:ℝ)*p*(1-p)+((n:ℝ)*p-m)^2+mass n p m/64 := by
  rw [← centered]
  have he (w : ℕ) : mass n p w*trial m w^2 =
      mass n p w*((w:ℝ)-m)^2+if w=m then mass n p m/64 else 0 := by
    by_cases h : w=m
    · subst w
      simp only [trial,ite_true,sub_self]
      ring
    · simp [trial,h]
  simp only [average,he,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr (by omega :
    m < n+1))]

/-- In the range n = 4m the squared norm is controlled by the
squared displacement and two multiples of the spike location. -/
theorem trial_size (hm : 0 < m) (hp : p ∈ Ioo (0:ℝ) 1) :
    average (4*m) p (fun w => trial m w^2) ≤
      (4*(m:ℝ)*p-m)^2+2*m := by
  have hh : mass (4*m) p m ≤ 1 := by
    rw [← total (4*m) p]
    exact single_le_sum (fun i hi => (mass_pos hp (Nat.le_of_lt_succ (mem_range.mp hi))).le)
      (mem_range.mpr (by omega))
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [trial_norm (by omega)]
  push_cast
  linarith only [hh,h₁,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (2*p-1))]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
