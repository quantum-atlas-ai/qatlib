/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Registers

@[expose] public section

/-!
# Drawing a nonnegative input table with a zero-total fallback
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Draw

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

variable [Fintype X]

/-- A normalized table, using a fixed state if all weights vanish. -/
def categorical (z : X) (w : X → ℝ) (x : X) :=
  if 0 < ∑ b, w b then w x/(∑ b, w b) else if x = z then 1 else 0

theorem categorical_nonneg (z : X) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (x : X) :
    0 ≤ categorical z w x := by
  rw [categorical]
  split
  · exact div_nonneg (hw x) (by positivity)
  · split <;> norm_num

theorem categorical_total (z : X) (w : X → ℝ) :
    ∑ x, categorical z w x = 1 := by
  by_cases hs : 0 < ∑ a, w a
  · simp only [categorical,ite_eq_left hs,←Finset.sum_div,div_self hs.ne']
  · simp [categorical,hs]

theorem scale_categorical (z : X) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (x : X) :
    (∑ a, w a) * categorical z w x = w x := by
  by_cases hs : 0 < ∑ a, w a
  · rw [categorical,ite_eq_left hs,mul_div_cancel₀ _ hs.ne']
  · have he := le_of_not_gt hs
    have ht := Finset.sum_nonneg (s:=Finset.univ) fun x _ => hw x
    have hx := Finset.single_le_sum (s:=Finset.univ)
      (fun x _ => hw x) (Finset.mem_univ x)
    rw [le_antisymm he ht,zero_mul,le_antisymm (hx.trans he) (hw x)]

/-- An independent uniform time and categorical letter. -/
def slot (r : ℕ) (z : X) (w : X → ℝ) (b : Fin r × X) :=
  (1/(r:ℝ)) * categorical z w b.2

theorem slot_total (hr : 0 < r) (z : X) (w : X → ℝ) :
    ∑ b, slot r z w b = 1 := by
  simp only [slot,Fintype.sum_prod_type,←Finset.mul_sum,categorical_total,mul_one,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem scale_slot (hr : 0 < r) (z : X) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (i : Fin r) (x : X) :
    ((r:ℝ) * ∑ a, w a) * slot r z w (i,x) = w x := by
  rw [slot,mul_mul_mul_comm,mul_div_cancel₀ _ (by positivity),one_mul,scale_categorical z hw]

end Qatlib.Papers.LindbladSim16.MainResults.Draw
