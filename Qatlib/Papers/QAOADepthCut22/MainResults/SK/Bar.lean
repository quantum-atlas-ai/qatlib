/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.SK.Iteration

@[expose] public section

/-!
# The SK involution and Lemma 7

The highest disagreement is the same before and after the suffix
transform. Flipping both edge signs there corresponds to applying
prime to the restored path.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.SK

open Definitions Message

variable {p : ℕ}


/-- Level in the restored coordinates. -/
def level (u : Edges p) := T (path u)

theorem level_iff (u : Edges p) (t : ℕ) :
    level u ≤ t ↔ ∀ r : Fin p, t ≤ r.val → u.1 r = u.2 r := by
  constructor
  · intro h r hr
    have hl : T (path u) ≤ r.val := h.trans hr
    have he : (hat (path u)).1 r = (hat (path u)).2 r := by
      simp only [hat,matched _ hl,inner_matched _ (hl.trans (Nat.le_succ _))]
    rw [hat_path] at he
    exact he
  · intro h
    by_contra hh
    have hd := depth_bound (path u)
    unfold level at hh
    let r : Fin p := ⟨T (path u)-1,by omega⟩
    have he : T (path u) = r.val+1 := by simp only [r];omega
    have hu := h r (by omega)
    have hf : (hat (path u)).1 r = (hat (path u)).2 r := by rw [hat_path];exact hu
    simp only [hat,inner_matched (path u) he.le] at hf
    exact mismatch _ he (by simpa using hf)

theorem symmetric_edges (u : Edges p) : level u = 0 ↔ ∀ r, u.1 r = u.2 r := by
  simpa only [Nat.le_zero,zero_le,forall_const] using level_iff u 0

/-- The edge operation induced by prime. -/
def bar (u : Edges p) := hat (prime (path u))

theorem path_bar (u : Edges p) : path (bar u) = prime (path u) := by
  apply coordinates_injective
  simp only [hat_path,path_middle,prime_middle,bar]

theorem level_bar (u : Edges p) : level (bar u) = level u := by
  rw [level,path_bar,prime_level,level]

theorem bar_twice (u : Edges p) : bar (bar u) = u := by
  rw [bar,path_bar,prime_twice,hat_path]

private theorem flip_edge (x y : Bool) (n i : ℕ) :
    ((if i < n then !x else x) ^^ (if i+1 < n then !y else y)) =
      if n = i+1 then !(x ^^ y) else x ^^ y := by
  split_ifs <;> first | omega | simp

/-- Eq. (B.3), now in the edge coordinates themselves. -/
theorem bar_edge (u : Edges p) (r : Fin p) :
    (bar u).1 r = (if level u = r.val+1 then !(u.1 r) else u.1 r) ∧
    (bar u).2 r = (if level u = r.val+1 then !(u.2 r) else u.2 r) := by
  have h (a : Bits p) :
      (hat (prime a)).1 r = (if T a = r.val+1 then !((hat a).1 r) else (hat a).1 r) ∧
      (hat (prime a)).2 r = (if T a = r.val+1 then !((hat a).2 r) else (hat a).2 r) := by
    simp only [hat,prime_left,prime_right,(inner_prime a r).1,(inner_prime a r).2,flip_edge]
    exact ⟨trivial,trivial⟩
  have hh := h (path u)
  rw [hat_path] at hh
  exact hh

theorem lemma_seven (β γ : Fin p → ℝ) (m : ℕ) (u : Edges p) :
    (level u = 0 → H β γ m (path u) = 1) ∧
    H β γ m (path (bar u)) = H β γ m (path u) := by
  refine ⟨fun h => H_symmetric β γ m ((symmetric_iff _).mp h),?_⟩
  rw [path_bar,H_prime]

end Qatlib.Papers.QAOADepthCut22.MainResults.SK
