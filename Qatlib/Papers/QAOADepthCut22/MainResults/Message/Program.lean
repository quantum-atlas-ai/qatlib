/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Pass
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A counted implementation of the all-depth readout

Loop over nonempty positive columns and finish with the center pass.
Copying the square matrix at each step is charged as well. Each pass
reads the previous matrix without recomputing its entries.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


namespace Loops

variable (β γ : Fin p → ℝ)

/-- Copy the previous table, replacing just one upper column. -/
def put (M : Fin p → Fin p → ℂ) (s : Fin p) (x : Fin s.val → ℂ)
    (r j : Fin p) : ℂ :=
  if h : j = s ∧ r.val < s.val then x ⟨r.val,h.2⟩ else M r j

/-- Cell count of the passes before any matrix copies. -/
def cost (p n : ℕ) :=
  ∑ u ∈ Finset.range n, (histories p (u+1)).card * cells p (u+1)

/-- The table starts at column zero. At every step exactly one column
is evaluated and stored. -/
def table : (n : ℕ) → n < p → (Fin p → Fin p → ℂ) × ℕ
  | 0,_ => (fun _ _ => 0,p*p)
  | n+1,h =>
    let x := table n (Nat.lt_of_succ_lt h)
    let s : Fin p := ⟨n+1,h⟩
    let y := column β γ x.1 s
    (put x.1 s y.1,x.2 + y.2 + p*p)

theorem put_place (s : Fin p) :
    put (place β γ s.val) s (fun r => updates β γ (place β γ s.val) s (Fin.castLE s.isLt.le r))
      = place β γ (s.val+1) := by
  funext r j
  rw [put,place]
  by_cases h : j = s
  · subst j
    simp only [true_and]
    split
    · rename_i hl
      rw [ite_eq_left (show r < s from hl)]
      rfl
    · rename_i hl
      rw [ite_eq_right (show ¬ r < s from hl)]
  · simp only [h,show ¬ j.val = s.val from fun he => h (Fin.ext he),false_and,
      dite_false,ite_false]

theorem table_spec {n : ℕ} (h : n < p) :
    table β γ n h = (place β γ (n+1),cost p n + (n+1)*(p*p)) := by
  induction n with
  | zero =>
    rw [table]
    have he : place β γ 1 = fun _ _ => 0 := by
      funext r j
      have hf : ¬ (j.val = 0 ∧ r < j) := fun h =>
        Nat.not_lt_zero r.val (h.1 ▸ (show r.val < j.val from h.2))
      simp only [place,ite_eq_right hf]
    simp only [he,cost,Finset.range_zero,Finset.sum_empty,one_mul,zero_add]
  | succ n ih =>
    simp only [table,ih,column_spec,Fin.val_mk]
    rw [cost,cost,Finset.sum_range_succ]
    congr 1
    · exact put_place β γ ⟨n+1,h⟩
    · ring

def readout (z : Fin p → ℂ) :=
  let y := sum p (fun r => ((γ r : ℂ) * (z r ^ 2 - star (z r) ^ 2),0))
  (Complex.I / 2 * y.1,y.2+1)

theorem readout_spec (z : Fin p → ℂ) : readout γ z = (readColumn γ z,p+1) := by
  let f := fun r => (γ r : ℂ) * (z r ^ 2 - star (z r) ^ 2)
  have hf := sum_spec (fun r => (f r,0)) f (fun _ => rfl)
  change (Complex.I / 2 * (sum p (fun r => (f r,0))).1,
    (sum p (fun r => (f r,0))).2+1) = _
  rw [hf]
  simp only [Nat.zero_add,Nat.mul_one]
  rfl

/-- The full run, including initialization, table copies and readout. -/
def program (hp : 0 < p) :=
  let M := table β γ (p-1) (by omega)
  let z := last β γ M.1
  let y := readout γ z.1
  (y.1,M.2 + z.2 + y.2)

theorem program_spec (hp : 0 < p) :
    program β γ hp = (nuPInf β γ,cost p p + p*(p*p) + (p+1)) := by
  have hc : cost p p = cost p (p-1) + (histories p p).card * cells p p := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [cost,cost,Nat.succ_sub_one,Finset.sum_range_succ]
  simp only [program,table_spec,Nat.sub_add_cancel hp,last_spec,readout_spec,placement_value]
  rw [hc]
  congr 1
  ring

end Loops

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
