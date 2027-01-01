/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Bitonic.Arc

@[expose] public section

/-!
# The network sorts by any natural-valued key
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Bitonic

variable {I X : Type} {n d k b : ℕ}

variable (key : X → ℕ) (t : ℕ)

theorem halves {x y : Fin n → X} (hk : k ≤ n+n)
    (hx : Prefix key t x (min k n)) (hy : Prefix key t y (k-n)) :
    Prefix key t (n:=n+n) (Fin.append x y) k := by
  refine ⟨hk,fun i => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left,hx.2,Fin.val_castAdd]
    omega
  · rw [Fin.append_right,hy.2,Fin.val_natAdd]
    omega

theorem arc_of_sorted {l : ℕ} {x y : Fin n → X} (hn : 0 < n)
    (hx : Prefix key t x k) (hy : Prefix key t y l) :
    Arc key t (n:=n+n) (Fin.append x (reverse y)) (k+l) := by
  have hk := hx.1
  have hl := hy.1
  refine ⟨by omega,l,by omega,fun i => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left,hx.2,Fin.val_castAdd,shift]
    split <;> omega
  · rw [Fin.append_right,reverse,hy.2,Fin.val_natAdd,Fin.val_rev,shift]
    split <;> omega

theorem merged (x : Fin (ports d) → X) (hx : Arc key t x k) :
    Prefix key t (merge key d x) k := by
  induction d generalizing k with
  | zero =>
    obtain ⟨hk,s,hs,h⟩ := hx
    refine ⟨hk,fun i => ?_⟩
    have hz : s = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hs)
    rw [merge,h,hz,shift,zero_add,ite_eq_left i.isLt]
  | succ d ih =>
    have hh := arc_pair key t (n:=ports d) x hx
    rw [merge]
    exact halves key t hx.1 (ih _ hh.1) (ih _ hh.2)

theorem threshold (d : ℕ) (x : Fin (ports d) → X) :
    ∃ k, Prefix key t (sort key d x) k := by
  induction d with
  | zero =>
    let _ : Subsingleton (Fin (ports 0)) := inferInstanceAs (Subsingleton (Fin 1))
    let i : Fin (ports 0) := ⟨0,by decide⟩
    by_cases h : key (x i) ≤ t
    · exact ⟨1,le_rfl,fun j => by rw [sort,Subsingleton.elim j i]; exact iff_of_true h i.isLt⟩
    · exact ⟨0,Nat.zero_le _,fun j => by rw [sort,Subsingleton.elim j i]; simp [h]⟩
  | succ d ih =>
    obtain ⟨k,hk⟩ := ih (first (n:=ports d) x)
    obtain ⟨l,hl⟩ := ih (second (n:=ports d) x)
    rw [sort]
    exact ⟨k+l,merged key t _ (arc_of_sorted key t (ports_pos d) hk hl)⟩

theorem sorted (d : ℕ) (x : Fin (ports d) → X) :
    Monotone (fun i => key (sort key d x i)) := by
  intro i j hij
  obtain ⟨_,_,hk⟩ := threshold key (key (sort key d x j)) d x
  exact (hk i).mpr (lt_of_le_of_lt hij ((hk j).mp le_rfl))

end Qatlib.Papers.LindbladSim16.MainResults.Bitonic
