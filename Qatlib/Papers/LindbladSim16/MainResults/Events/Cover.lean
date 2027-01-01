/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Events.Checks
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Lookup

@[expose] public section

/-!
# Characterizing the active record list of a low-weight word
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Events

open Qatlib.Papers.LindbladSim16.MainResults

variable {I X Y : Type} {n r h k b d g : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (Small activeList lookup)

variable [DecidableEq X] {z : X}

/-- The live records are precisely the occupied sites of a given word,
including their physical positions and payloads. -/
def Covers (x : Fin n → Event r X) (a : Small z r h) :=
  ∀ i u, (∃ j, x j = (true,i,u)) ↔ a.val i = u ∧ a.val i ≠ z

theorem covers_sort (x : Fin (Bitonic.ports d) → Event r X) (a : Small z r h)
    (hc : Covers x a) : Covers (Bitonic.sort key d x) a := by
  intro i u
  have he := (Bitonic.sort_perm key d x).mem_iff (a:=(true,i,u))
  simp only [List.mem_ofFn] at he
  exact he.trans (hc i u)

def canonical (z : X) (a : Fin r → X) (i : Fin r) : Event r X :=
  (decide (a i ≠ z),i,a i)

/-- The full timeline in decreasing time order with blank sites deleted. -/
def timeline (z : X) (a : Fin r → X) :=
  (List.ofFn (canonical z a)).reverse.filter (fun e => e.1)

theorem timeline_mem (a : Fin r → X) (z : X) (e : Event r X) :
    e ∈ timeline z a ↔ e.1 = true ∧ a e.2.1 = e.2.2 ∧ a e.2.1 ≠ z := by
  rcases e with ⟨live,i,v⟩
  cases live
  · simp [timeline]
  · simp [timeline,canonical]
    tauto

theorem active_filter (a : Fin r → X) (z : X) :
    (List.ofFn a).reverse.filter (fun t => decide (t ≠ z)) = activeList z a := by
  induction r with
  | zero => simp [activeList]
  | succ r ih =>
    rw [List.ofFn_succ,List.reverse_cons,List.filter_append,ih,activeList]
    by_cases ha : a 0 = z <;> simp [ha]

theorem timeline_payload (a : Fin r → X) (z : X) :
    (timeline z a).map (fun e => e.2.2) = activeList z a := by
  rw [←active_filter]
  let f : Event r X → X := fun e => e.2.2
  have he : List.ofFn a = (List.ofFn (canonical z a)).map f := by
    rw [List.map_ofFn]
    rfl
  rw [he,←List.map_reverse,List.filter_map,timeline]
  apply congrArg (List.map f)
  apply List.filter_congr
  intro x hx
  rw [List.mem_reverse,List.mem_ofFn] at hx
  obtain ⟨i,rfl⟩ := hx
  rfl

end Qatlib.Papers.LindbladSim16.MainResults.Events
