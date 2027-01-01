/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Table

@[expose] public section

/-!
# Finite representations of partial scan results

A frame at depth n has only n observable entries, together with a
four-coordinate functional. The list representation permits independent
small reductions. Restoring a verified result preserves exactly these
components, with no rounding or additional error.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Checkpoint

/-- The three natural numbers making up a real interval. -/
abbrev Cell := ℕ × ℕ × ℕ

/-- Four intervals in their natural order. -/
abbrev Group := Cell × Cell × Cell × Cell

/-- A finite partial response. -/
abbrev Record := Group × List (Cell × Cell)

/-- Store a single interval. -/
def store (x : Ball) : Cell := (x.p,x.n,x.r)

/-- Restore a single interval. -/
def load (x : Cell) : Ball := ⟨x.1,x.2.1,x.2.2⟩

theorem load_store (x : Ball) : load (store x) = x := rfl

/-- Save the scalar coefficients and all visible entries. -/
def save (n : ℕ) (x : Frame Ball) : Record :=
  ((store x.dual.a,store x.dual.z,store x.dual.u,store x.dual.d),
   (List.range n).map fun i => (store (x.entry i).1,store (x.entry i).2))

/-- Recover a response. Only indices within the saved list are used. -/
def restore (x : Record) : Frame Ball :=
  ⟨⟨load x.1.1,load x.1.2.1,load x.1.2.2.1,load x.1.2.2.2⟩,fun i =>
    let y := x.2[i]?.getD default
    (load y.1,load y.2)⟩

theorem dual (n : ℕ) (x : Frame Ball) : (restore (save n x)).dual = x.dual := rfl

theorem entry (n : ℕ) (x : Frame Ball) {i : ℕ} (hi : i < n) :
    (restore (save n x)).entry i = x.entry i := by
  simp [restore,save,hi,load_store]

theorem save_eq (n : ℕ) (x y : Frame Ball) (hd : x.dual = y.dual)
    (he : ∀ i < n, x.entry i = y.entry i) :
    save n x = save n y := by
  simp only [save,hd]
  congr 1
  exact List.map_congr_left fun i hi => by rw [he i (List.mem_range.mp hi)]

/-- Replacing the three children by their finite records preserves
the entire finite record of the next level. -/
theorem join (n : ℕ) (v : Four Ball) (c s : Ball) (f : Field Ball) (l r : Ball)
    (x y z : Frame Ball) :
    save (n+1) (Drive.gather n v c s f l r x y z) =
    save (n+1) (Drive.gather n v c s f l r (restore (save n x)) (restore (save n y))
        (restore (save n z))) := by
  refine save_eq _ _ _ rfl ?_
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
  · simp only [Drive.gather,ite_eq_right h.ne,Drive.earlier,entry n _ h]
  · simp only [Drive.gather,ite_true,dual]

/-- A successful test on the saved final frame checks the original row. -/
theorem replay {T : Table} {n : ℕ} {x : Frame Ball}
    (h : T.Replays n (restore (save n x))) : T.Replays n x := by
  intro i
  rw [h i]
  unfold Table.merge
  rw [dual]
  by_cases hi : i.val = n
  · rw [ite_eq_left hi,ite_eq_left hi]
  · rw [entry n x (show i.val < n by omega)]

end Checkpoint

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
