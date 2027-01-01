/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Events.Chronology

@[expose] public section

/-!
# Reading an active slot directly from the sorted physical array
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Events

open Qatlib.Papers.LindbladSim16.MainResults

variable {I X Y : Type} {n r h k b d g : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small lookup)

theorem read_slot (z : X) (x : Fin n → Event r X)
    (hx : Monotone (fun i => key (x i))) (i : Fin n) :
    (((List.ofFn x).filter (fun e => e.1)).map (fun e => e.2.2)).getD i.val z = label z (x i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases h : (x 0).1 with
    | false =>
      have hn (j : Fin (n+1)) : (x j).1 = false := by
        have he := hx (Fin.zero_le j)
        change key (x 0) ≤ key (x j) at he
        rw [key,h] at he
        exact Bool.eq_false_iff.mpr (fun hh =>
          (not_lt_of_ge he) ((active _).mpr hh))
      have he : (List.ofFn x).filter (fun e => e.1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
        simp [hn]
      rw [he]
      simp [label,hn,List.getD]
    | true =>
      have hm : Monotone (fun j : Fin n => key (x j.succ)) :=
        fun _ _ h => hx (Fin.succ_le_succ_iff.mpr h)
      rw [List.ofFn_succ,List.filter_cons_of_pos h,List.map_cons]
      cases i using Fin.cases with
      | zero => simp [label,h]
      | succ j =>
        rw [Fin.val_succ,List.getD_cons_succ]
        exact ih (fun v => x v.succ) hm j

variable [DecidableEq X] {z : X}

/-- Sorting the sampled records produces the original lookup sequence
including all identity padding on the unused slots. -/
theorem lookup_eq {x : Fin (Bitonic.ports d) → Event r X} {a : Small z r h}
    (hh : h ≤ Bitonic.ports d) (hu : Unique x) (hc : Covers x a) (i : Fin h) :
    label z (Bitonic.sort key d x (i.castLE hh)) = lookup a i := by
  have hs := Bitonic.sorted key d x
  rw [←read_slot _ _ hs,payloads hs ((unique_sort x).mpr hu) (covers_sort x a hc)]
  rfl

end Qatlib.Papers.LindbladSim16.MainResults.Events
