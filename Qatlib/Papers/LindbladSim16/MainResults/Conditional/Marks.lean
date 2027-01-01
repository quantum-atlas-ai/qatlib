/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Conditional.Combine
public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Proposal

@[expose] public section

/-!
# Conditional marks on precisely the occupied jump positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Conditional

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (Small vacant support support_card count_support bit count labels address)
open Qatlib.Papers.LindbladSim16.MainResults.Draw

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] [DecidableEq Y] {z : X} {u : Y}

open scoped Classical

variable [Fintype Y] {s : Sample X r h} (u : Y) (w : X → Y → ℝ)

/-- Draw an indicator mark in each slot from its own proposed jump.
All h slots can be processed independently and identically. -/
def marks (s : Sample X r h) (f : Fin h → Y) :=
  ∏ i, categorical u (w (s.2 i).2) (f i)

theorem prefix_match (s : Sample X r h) (a : Small (z,u) r h) :
    (∑ f : Fin h → Y, if Matches s f a then marks u w s f else 0) =
      ∏ i : Fin s.1, categorical u (w (used s i).2) (a.val (used s i).1).2 := by
  let hk := Nat.le_of_lt_succ s.1.isLt
  let g := fun i : Fin s.1 => (a.val (used s i).1).2
  let v := fun i : Fin h => categorical u (w (s.2 i).2)
  have he (f : Fin h → Y) : Matches s f a ↔ active hk f = g := funext_iff.symm
  have hh := active_sum hk v (fun i => categorical_total _ _) (fun b => if b=g then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hh
  simp only [he]
  exact hh

theorem product_ordered (hs : keep z s) (g : Fin r → X → ℝ) :
    (∏ i : Fin s.1, g (used s i).1 (used s i).2) =
    ∏ j ∈ support (output z s), g j ((output z s).val j) := by
  have hv : Valid z (used s) := hs
  refine Finset.prod_bij (fun i _ => (used s i).1) ?_ ?_ ?_ ?_
  · intro i _
    rw [support,output,hv.decode_val]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hv.occurs _).mpr ⟨i,rfl⟩⟩
  · exact fun _ _ _ _ he => hv.1 he
  · intro j hj
    rw [support,output,hv.decode_val] at hj
    obtain ⟨i,hi⟩ := (hv.occurs _).mp (Finset.mem_filter.mp hj).2
    exact ⟨i,Finset.mem_univ _,hi⟩
  · intro i _
    rw [output,hv.decode_val,hv.read]

theorem mark_law (hs : keep z s) (a : Small (z,u) r h) :
    (∑ f : Fin h → Y, if Matches s f a then marks u w s f else 0) =
    ∏ j ∈ support (output z s), categorical u (w ((output z s).val j)) (a.val j).2 :=
  (prefix_match u w s a).trans (product_ordered hs (fun i x => categorical u (w x) (a.val i).2))

end Qatlib.Papers.LindbladSim16.MainResults.Conditional
