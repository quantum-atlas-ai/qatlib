/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Read
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Words

@[expose] public section

/-!
# Splitting joint words into jump and extra positions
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

/-- Extra indicator at a drift position. Jump sites are left blank. -/
def extra (z : X) (u : Y) (p : X × Y) := if p.1 = z then p.2 else u

theorem split_count (a : Fin r → X × Y) :
    count (z,u) a = count z (labels a) + count u (fun i => extra z u (a i)) := by
  simp only [count,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (a i).1 = z
  · simp [bit,labels,extra,hi,Prod.ext_iff]
  · simp [bit,labels,extra,hi,Prod.ext_iff]

/-- A joint low-weight word determines a low-weight extra word. -/
def extras (a : Small (z,u) r h) : Small u r h :=
  ⟨fun i => extra z u (a.val i),
    (Nat.le_add_left _ (count z (labels a.val))).trans
      ((split_count (z:=z) (u:=u) a.val).symm.trans_le a.property)⟩

/-- Positions in the two registers are disjoint and fit in h records. -/
def Fits (j : Small z r h) (d : Small u r h) :=
  ((support j).card + (support d).card ≤ h) ∧
    ∀ i, j.val i ≠ z → d.val i = u

theorem split_card (a : Small (z,u) r h) :
    (support a).card = (support (address a)).card + (support (extras a)).card := by
  simp only [support,←count_support]
  exact split_count a.val

theorem fits_extras (a : Small (z,u) r h) : Fits (address a) (extras a) := by
  refine ⟨(split_card a).symm.trans_le (support_card a),?_⟩
  intro i hi
  exact ite_eq_right hi

/-- Put an arbitrary coefficient choice at every jump site. -/
def join (j : Small z r h) (d : Small u r h) (f : Fin r → Y) (i : Fin r) :=
  (j.val i,if j.val i = z then d.val i else f i)

theorem Fits.extras {j : Small z r h} {d : Small u r h} (hf : Fits j d) (f : Fin r → Y) :
    (fun i => extra z u (join j d f i)) = d.val := by
  funext i
  by_cases hi : j.val i = z
  · simp [extra,join,hi]
  · simp [extra,join,hi,hf.2 i hi]

theorem Fits.bound {j : Small z r h} {d : Small u r h} (hf : Fits j d) (f : Fin r → Y) :
    count (z,u) (join j d f) ≤ h := by
  rw [split_count,hf.extras f,show labels (join j d f) = j.val by rfl,count_support,count_support]
  exact hf.1

end Qatlib.Papers.LindbladSim16.MainResults.Conditional
