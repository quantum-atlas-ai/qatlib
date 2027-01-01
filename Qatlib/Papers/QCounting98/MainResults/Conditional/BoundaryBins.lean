/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.Margin
public import Qatlib.Papers.QCounting98.MainResults.Frequency.Actual
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The three folded bins at frequencies strictly between zero and one
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Conditional

open Real (pi sqrt sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open scoped Classical

variable {P : ℕ} {φ f : ℝ}

/-- The desired raw bins are those whose folded distance from the true
frequency is strictly below one. -/
def near (f : ℝ) (z : Fin P) : Prop := |f - sourceFold P z| < 1

/-- The negative unit label contributes a kernel term of offset `f+1`.
The zero label occurs only once. -/
theorem edge_bins (hp : 4 ≤ P) (he : (P : ℝ) * φ = f) (hl : 0 < f) (hu : f < 1) :
    sincSq f + sincSq (f-1) + sincSq (f+1) ≤ mass φ (near (P := P) f) := by
  let z : Fin P := ⟨0, by omega⟩
  let w : Fin P := ⟨1, by omega⟩
  have hw : near f w := by
    unfold near
    rw [show sourceFold P w = 1 by unfold sourceFold w; dsimp; omega, Nat.cast_one]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hz : near f z := by simpa [near,sourceFold,z,abs_of_pos hl]
  have hv : near f (mirror w) := by rwa [near, fold_mirror]
  have hh := subset_mass φ (near f) {mirror w, z, w} (by
    intro u h
    rcases mem_insert.mp h with hu | hu
    · rwa [hu]
    rcases mem_insert.mp hu with hu | hu
    · rwa [hu]
    rwa [mem_singleton.mp hu])
  have hne : mirror w ∉ ({z,w} : Finset (Fin P)) := by
    simp [z,w,mirror,Fin.ext_iff]
    omega
  rw [sum_insert hne, sum_pair (show z ≠ w by simp [z,w]), add_comm] at hh
  apply le_trans _ hh
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact offset φ z (by simpa [z]) hl.ne'
  · exact offset φ w (by simp [w,he]) (by linarith)
  rw [kernel_mirror, ← sinc_neg]
  exact offset (-φ) w (by simp [w]; linarith) (by linarith)

/-- Both small positive frequencies and those close to one use three
allowed labels. The bound at zero tends to one quadratically. -/
theorem left_edge (hp : 4 ≤ P) (he : (P : ℝ) * φ = f) (hl : 0 < f) (hu : f < 1) :
    (f ≤ 1/4 → 1-2*f^2 < mass φ (near (P := P) f)) ∧
    (1/4 ≤ f → threshold f < mass φ (near (P := P) f)) := by
  have h := edge_bins hp he hl hu
  refine ⟨fun hx => (small hl hx).trans_le h, ?_⟩
  intro hx
  apply lt_of_lt_of_le _ h
  rcases le_or_gt f (3/4) with ht | ht
  · exact lt_of_le_of_lt (threshold_le hl) (three_bins (abs_le.mpr ⟨by linarith, by linarith⟩))
  have hb := corner (sub_pos.mpr hu) (by linarith)
  rw [show 1-f-1 = -f by ring, sinc_neg, show 1-f = -(f-1) by ring, sinc_neg, add_comm] at hb
  have hn : 0 ≤ sincSq (f+1) := by unfold sincSq; positivity
  exact lt_of_le_of_lt (remote ht.le) (hb.trans_le (le_add_of_nonneg_right hn))

end Qatlib.Papers.QCounting98.MainResults.Conditional
