/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Events.Cover

@[expose] public section

/-!
# Exact reconstruction of the noncommuting chronological list
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Events

open Qatlib.Papers.LindbladSim16.MainResults

variable {I X Y : Type} {n r h k b d g : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (Small activeList lookup)

variable [DecidableEq X] {z : X} {x : Fin n → Event r X} {a : Small z r h}

omit [DecidableEq X] in
theorem active_order (hx : Monotone (fun i => key (x i))) (hu : Unique x) :
    ((List.ofFn x).filter (fun e => e.1)).Pairwise (fun p q => q.2.1 < p.2.1) := by
  rw [List.pairwise_filter,List.pairwise_ofFn]
  intro i j hij hi hj
  have hh := hx hij.le
  have he := (unique_iff _).mp hu
  rw [List.pairwise_ofFn] at he
  have hn := he hij hi hj
  have h₁ := (x i).2.1.isLt
  have h₂ := (x j).2.1.isLt
  change key (x i) ≤ key (x j) at hh
  rw [key,key,ite_eq_left hi,ite_eq_left hj] at hh
  omega

theorem timeline_order (z : X) (a : Fin r → X) :
    (timeline z a).Pairwise (fun p q => q.2.1 < p.2.1) := by
  rw [timeline,List.pairwise_filter,List.pairwise_reverse,List.pairwise_ofFn]
  intro i j hij _ _
  exact hij

theorem records (hx : Monotone (fun i => key (x i))) (hu : Unique x) (hc : Covers x a) :
    (List.ofFn x).filter (fun e => e.1) = timeline z a.val := by
  have hs := active_order hx hu
  have ht := timeline_order z a.val
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (not_lt_of_ge h₂.le h₁).elim)
    hs ht ?_
  have ha := hs.imp (S:=fun p q => p ≠ q) (fun h he => by subst he; exact (lt_irrefl _ h).elim)
  have hb := ht.imp (S:=fun p q => p ≠ q) (fun h he => by subst he; exact (lt_irrefl _ h).elim)
  rw [List.perm_ext_iff_of_nodup (List.nodup_iff_pairwise_ne.mpr ha)
    (List.nodup_iff_pairwise_ne.mpr hb)]
  rintro ⟨b,i,y⟩
  rw [List.mem_filter,List.mem_ofFn,timeline_mem]
  cases b <;> simp [hc i y]

theorem payloads (hx : Monotone (fun i => key (x i))) (hu : Unique x) (hc : Covers x a) :
    ((List.ofFn x).filter (fun e => e.1)).map (fun e => e.2.2) = activeList z a.val := by
  rw [records hx hu hc,timeline_payload]

end Qatlib.Papers.LindbladSim16.MainResults.Events
