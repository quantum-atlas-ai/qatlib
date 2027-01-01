/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Capped
public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Envelope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Inductive tail bounds for every capped search history
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Real (sin cos)
variable {x y a r : ℝ}
variable {p : Parameters}

variable {A B C D E F b c e g j h : ℝ}

/-- A budget at multiplicative scale a. The crossing width r is
arbitrary in the source interval. -/
def Budget (a A B C : ℝ) : Prop :=
  ∀ (p : Parameters), scale p ≤ 0.41 → ∀ r : ℝ, 1 ≤ r → r ≤ 1.2 →
    ∀ n : ℕ, future p (min (a*r) p.cap) n ≤ A+B*(1.2-r)+C*scale p

/-- The coarse geometric bound terminates a finite sequence of
sharper estimates at an arbitrary late window. -/
theorem end_budget (ha : 1 ≤ a) (hb : 5/4*(1.2*a)+3/2 ≤ A) :
    Budget a A 0 0 := by
  intro p _ r hl hu n
  have hx : 1 ≤ a*r := by nlinarith
  have he : a*r ≤ 1.2*a := by nlinarith
  have hm : min (a*r) p.cap ≤ 1.2*a := (min_le_left _ _).trans he
  linarith only [hb,hm,coarse p (le_min hx p.capped) n]

/-- The nonnegative slope bounds are discounted using the smaller
available upper estimate on the failure probability. -/
def Transition (a A B C c b e h D E F : ℝ) : Prop :=
  (1 ≤ 4*a*(h-1/2) ∨ c+0.2*b+0.41*e ≤ h) ∧
  0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧ 0 ≤ F ∧
    1.2*a/2 + c*D ≤ A ∧ -a/2 + b*D + h*E ≤ B ∧ e*D + h*F ≤ C

private theorem appraise (hs : scale p ≤ 0.41) (hl : 1 ≤ r) (hu : r ≤ 1.2)
    (hf : Fit a c b e g j) (hc : sin (2*(1.2*a)) ≤ 4*(1.2*a)*(c-1/2))
    (ht : Transition a A B C c b e h D E F) :
    fee p (a*r) + miss p (a*r)*(D+E*(1.2-r)+F*scale p) ≤ A+B*(1.2-r)+C*scale p := by
  obtain ⟨hh,_,_,_,hD,hE,hF,ha,hb,he⟩ := ht
  have hq := affine hs hl hu hf hc
  have hd := sub_nonneg.mpr hu
  have hp := scale_pos p
  have hx : miss p (a*r) ≤ h := by
    rcases hh with h₁|h₂
    · exact uniform p hf.1 hl h₁
    obtain ⟨_,hj,hg,_,_,h₃,h₄,_⟩ := hf
    have hz : 0 ≤ j := by rcases hj with ⟨_,rfl⟩|rfl <;> norm_num
    have he' : 0 ≤ e := by linarith
    linarith only [hq,h₂,mul_le_mul_of_nonneg_left hs he',
      mul_le_mul_of_nonneg_left hl (show 0 ≤ b by linarith)]
  have hy : 0 < a*r := by nlinarith [hf.1]
  have hn : 0 ≤ E*(1.2-r)+F*scale p := by positivity
  linarith only [charge p hy,ha,mul_le_mul_of_nonneg_right hb hd,
    mul_le_mul_of_nonneg_right he hp.le,mul_le_mul_of_nonneg_right hq hD,
    mul_le_mul_of_nonneg_right hx hn]

/-- A single certified backward induction step, including the case
where the real width has saturated earlier than the nominal index. -/
theorem budget_step (hf : Fit a c b e g j)
    (hc : sin (2*(1.2*a)) ≤ 4*(1.2*a)*(c-1/2))
    (hb : CapBudget (1.2*a) A)
    (ht : Transition a A B C c b e h D E F)
    (hn : Budget (6/5*a) D E F) :
    Budget a A B C := by
  intro p hs r hl hu n
  have hx : 1 ≤ a*r := by nlinarith [hf.1]
  have he : a*r ≤ 1.2*a := by nlinarith [hf.1]
  have hp := scale_pos p
  have hd := sub_nonneg.mpr hu
  have hA := ht.2.1
  have hB := ht.2.2.1
  have hC := ht.2.2.2.1
  rcases le_total p.cap (a*r) with hcap|hcap
  · rw [min_eq_right hcap]
    exact (at_cap hs (hcap.trans he) hb n).trans (by
      exact le_trans (le_add_of_nonneg_right (mul_nonneg hB hd))
        (le_add_of_nonneg_right (mul_nonneg hC hp.le)))
  rw [min_eq_left hcap]
  cases n with
  | zero => rw [future]; positivity
  | succ n =>
    rw [future,advance,← mul_assoc]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left
      (hn p hs r hl hu n) (chance p hx).1) _).trans (appraise hs hl hu hf hc ht)

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
