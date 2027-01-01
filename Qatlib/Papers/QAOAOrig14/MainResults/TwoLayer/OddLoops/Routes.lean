/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops.Family

@[expose] public section

/-!
# Two chordless routes across each cell

Both choices start at the port, end at position fourteen,
and use seven vertices. Position two records the choice.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops

/-- The two routes, written in traversal order. -/
def pick (b : Bool) (r : Fin 7) : Fin 15 :=
  match r.val with
  | 0 => 0
  | 1 => 1
  | 2 => if b then 2 else 6
  | 3 => if b then 11 else 7
  | 4 => if b then 10 else 12
  | 5 => if b then 9 else 13
  | _ => 14

/-- Port, exit and choice marker for the two simple routes. -/
theorem positions :
    (∀ b i j, pick b i = pick b j → i = j) ∧
    (∀ b i, pick b i = 0 ↔ i = 0) ∧
    (∀ b i, pick b i = 14 ↔ i = 6) ∧
    (∀ b i, pick b i = 2 ↔ b = true ∧ i = 2) := by
  decide +kernel

/-- For a move inside a cell, neither endpoint crosses the cell boundary. -/
def internal (u : Local) (d : Fin 3) :=
  (d = 0 → u.2 ≠ 14) ∧ (d = 1 → u.2 ≠ 0)

private theorem route_step : ∀ b i, i ≠ (6:Fin 7) →
    ∃ d : Fin 3, internal (false,pick b i) d ∧
      move (false,pick b i) d = (false,pick b (i+1)) := by
  unfold internal
  decide +kernel

private theorem route_edge : ∀ b i j d, internal (false,pick b i) d →
    move (false,pick b i) d = (false,pick b j) →
    (i ≠ 6 ∧ i+1 = j) ∨ (j ≠ 6 ∧ j+1 = i) := by
  unfold internal
  decide +kernel

variable {m : ℕ}

/-- Index of a chosen route, with the cell index first. -/
abbrev Pair (m : ℕ) := Fin (m+1) × Fin 7

/-- Advance one position, carrying to the next cell at the exit. -/
def advance (u : Pair m) : Pair m := (if u.2 = 6 then u.1+1 else u.1,u.2+1)

/-- Physical vertex corresponding to a cell and a route position. -/
def place (s : Fin (m+1) → Bool) (u : Pair m) : Vertex m :=
  (u.1,false,pick (s u.1) u.2)

/-- The chosen route visits every one of its vertices only once. -/
theorem place_injective (s : Fin (m+1) → Bool) : Function.Injective (place s) := by
  rintro ⟨j,i⟩ ⟨k,r⟩ h
  have hj : j = k := congrArg Prod.fst h
  subst k
  exact Prod.ext rfl (positions.1 (s j) i r (congrArg (fun v : Vertex m => v.2.2) h))

private theorem stationary (j : Fin (m+1)) (u : Local) (d : Fin 3) (h : internal u d) :
    neighbor (j,u) d = (j,move u d) := by
  refine Prod.ext ?_ (project _ _)
  fin_cases d
  · exact ite_eq_right (h.1 rfl)
  · exact ite_eq_right (h.2 rfl)
  · rfl

/-- Every adjacent pair of route positions realizes a physical edge. -/
theorem route_adj (s : Fin (m+1) → Bool) (u : Pair m) :
    (graph m).Adj (place s u) (place s (advance u)) := by
  rcases u with ⟨j,i⟩
  by_cases h : i = 6
  · subst i
    refine ⟨0,?_⟩
    have hi : ∀ b, pick b 6 = 14 := by decide
    have ht : ∀ b, pick b 0 = 0 := by decide
    simp only [neighbor,ite_true,next,move,place,advance,hi,ht,show (6:Fin 7)+1=0 by decide,
      show (14:Fin 15)+1=0 by decide]
  obtain ⟨d,hd,he⟩ := route_step (s j) i h
  refine ⟨d,?_⟩
  change neighbor (j,false,pick (s j) i) d = _
  rw [stationary j _ _ hd,he]
  simp [place,advance,h]

/-- There are no chords, even when two selected vertices lie
in different cells adjacent across the wrap. -/
theorem route_only (s : Fin (m+1) → Bool) (u v : Pair m)
    (h : (graph m).Adj (place s u) (place s v)) : advance u = v ∨ advance v = u := by
  rcases u with ⟨j,i⟩
  rcases v with ⟨l,r⟩
  obtain ⟨d,hd⟩ := h
  change neighbor (j,false,pick (s j) i) d = (l,false,pick (s l) r) at hd
  by_cases h : internal (false,pick (s j) i) d
  · rw [stationary j _ d h] at hd
    have he : j = l := congrArg Prod.fst hd
    subst l
    rcases route_edge (s j) i r d h (congrArg Prod.snd hd) with ⟨hi,he⟩|⟨hr,he⟩
    · exact Or.inl (by simp [advance,hi,he])
    · exact Or.inr (by simp [advance,hr,he])
  · simp only [internal,not_and_or,Classical.not_imp,not_not,positions.2.2.1,positions.2.1] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have hi : ∀ b, pick b 6 = 14 := by decide
      simp only [neighbor,next,move,ite_true,hi,show (14:Fin 15)+1=0 by decide] at hd
      have hl : j+1 = l := congrArg Prod.fst hd
      have hr : r = 0 := (positions.2.1 (s l) r).mp
        ((congrArg (fun v : Vertex m => v.2.2) hd).symm)
      exact Or.inl (by subst l; subst r; rfl)
    · change (j-1,false,(14:Fin 15)) = (l,false,pick (s l) r) at hd
      have hl : j-1 = l := congrArg Prod.fst hd
      have hr : r = 6 := (positions.2.2.1 (s l) r).mp
        ((congrArg (fun v : Vertex m => v.2.2) hd).symm)
      subst l
      subst r
      exact Or.inr (Prod.ext (sub_add_cancel _ _) rfl)

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops
