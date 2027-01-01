/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Bitonic.Network

@[expose] public section

/-!
# Threshold intervals and the opposite-port comparison
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Bitonic

variable {I X : Type} {n d k b : ℕ}

/-- Shift a bounded index around a circular register. -/
def shift (n s i : ℕ) := if s+i < n then s+i else s+i-n

theorem shift_lt {s i : ℕ} (hs : s < n) (hi : i < n) : shift n s i < n := by
  unfold shift
  split <;> omega

/-- Opposite ports exchange their two half-turn distances when the
shift wraps around the end of the register. -/
theorem fold_pair {s i : ℕ} (hs : s < n+n) (hi : i < n) :
    let a := if s < n then s else s-n
    let p := shift n a i
    let u := shift (n+n) s i
    let v := shift (n+n) s (n+i)
    (u=p ∧ v=p+n) ∨ (u=p+n ∧ v=p) := by
  dsimp only [shift]
  split_ifs <;> omega

variable (key : X → ℕ) (t : ℕ)

/-- For this threshold exactly the first k values are at or below it. -/
def Prefix (x : Fin n → X) (k : ℕ) :=
  k ≤ n ∧ ∀ i, key (x i) ≤ t ↔ i.val < k

/-- A circular block of k threshold hits, with arbitrary starting point. -/
def Arc (x : Fin n → X) (k : ℕ) :=
  k ≤ n ∧ ∃ s < n, ∀ i, key (x i) ≤ t ↔ shift n s i.val < k

theorem arc_pair (x : Fin (n+n) → X) (h : Arc key t x k) :
    Arc key t (lower key x) (min k n) ∧ Arc key t (upper key x) (k-n) := by
  obtain ⟨hk,s,hs,hx⟩ := h
  let a := if s < n then s else s-n
  have ha : a < n := by unfold a; split <;> omega
  have he (i : Fin n) :
      let p := shift n a i.val
      let u := shift (n+n) s i.val
      let v := shift (n+n) s (n+i.val)
      (u=p ∧ v=p+n) ∨ (u=p+n ∧ v=p) := fold_pair hs i.isLt
  constructor
  · refine ⟨min_le_right _ _,a,ha,fun i => ?_⟩
    rw [lower,first,second,low_iff,hx,hx]
    simp only [Fin.val_castAdd,Fin.val_natAdd]
    have hp := shift_lt ha i.isLt
    have hh := he i
    dsimp only at hh
    omega
  · refine ⟨by omega,a,ha,fun i => ?_⟩
    rw [upper,first,second,high_iff,hx,hx]
    simp only [Fin.val_castAdd,Fin.val_natAdd]
    have hh := he i
    dsimp only at hh
    omega

end Qatlib.Papers.LindbladSim16.MainResults.Bitonic
