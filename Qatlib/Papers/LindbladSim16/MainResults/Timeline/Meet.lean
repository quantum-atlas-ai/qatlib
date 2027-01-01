/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Timeline.Append
public import Qatlib.Papers.LindbladSim16.MainResults.Conditional.Sampler

@[expose] public section

/-!
# Orthogonality of the occupied sets as a single collision test
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Timeline

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Events (Event Apart Covers live)
open Qatlib.Papers.LindbladSim16.MainResults.Draw
  (Sample Trial used keep output Valid payload pass)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small support support_card)
open scoped Classical

variable {I X Y Z : Type} {n l r h k b d a m q : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Conditional (Fits Input good)
variable [DecidableEq X] [DecidableEq Y] {z : X} {u : Y}
  {s : Sample X r h} {t : Sample Y r h}

/-- Occupancy in a decoded word is witnessed by one active slot. -/
theorem occurs (hs : keep z s) (i : Fin r) :
    (output z s).val i ≠ z ↔ ∃ j : Fin h, j.val < s.1.val ∧ (s.2 j).1 = i := by
  have hv : Valid z (used s) := hs
  rw [output,hv.decode_val,hv.occurs]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j.castLE (Nat.le_of_lt_succ s.1.isLt),j.isLt,hj⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨⟨j.val,hj⟩,he⟩

theorem disjoint_iff (hs : keep z s) (ht : keep u t) (y v : Fin h → Z) :
    DisjointAt (stamp s y) (stamp t v) ↔
      ∀ i, (output z s).val i ≠ z → (output u t).val i = u := by
  simp only [DisjointAt,Apart,stamp,decide_eq_true_eq]
  constructor
  · intro h i hi
    by_contra hn
    obtain ⟨j,hj,he⟩ := (occurs hs i).mp hi
    obtain ⟨k,hk,hf⟩ := (occurs ht i).mp hn
    exact h j k hj hk (he.trans hf.symm)
  · intro h j k hj hk he
    exact ((occurs ht _).mpr ⟨k,hk,he.symm⟩) (h _ ((occurs hs _).mpr ⟨j,hj,rfl⟩))

/-- A failed outer validation decodes to the vacant word. Disable all
its slots so the conditional test is exact even on those records. -/
def merge (z : X) (s : Sample X r h) (t : Sample Y r h) (y v : Fin h → Z) :=
  Fin.append (mask (decide (keep z s)) (stamp s y)) (stamp t v)

theorem fits_valid (hs : keep z s) (ht : keep u t) (y v : Fin h → Z) :
    Fits (output z s) (output u t) ↔
      Events.Unique (merge z s t y v) ∧ live (merge z s t y v) ≤ h := by
  have hj : Valid z (used s) := hs
  have hd : Valid u (used t) := ht
  have h₁ := ((keep_iff z s y).mp hs).1
  have h₂ := ((keep_iff u t v).mp ht).1
  rw [merge,decide_eq_true hs,mask_on,unique_append,live_append,stamp_live,stamp_live,
    disjoint_iff hs ht, Fits]
  have he : (support (output z s)).card = s.1 := hj.card _
  have hf : (support (output u t)).card = t.1 := hd.card _
  rw [he,hf]
  tauto

theorem fits_bad (hs : ¬keep z s) (ht : keep u t) (y v : Fin h → Z) :
    Fits (output z s) (output u t) ↔
      Events.Unique (merge z s t y v) ∧ live (merge z s t y v) ≤ h := by
  have h₂ := ((keep_iff u t v).mp ht).1
  have hv : output z s = Truncation.vacant z r h := by
    erw [output,Draw.decode,dite_eq_right hs]
  have hm : t.1.val ≤ h := Nat.le_of_lt_succ t.1.isLt
  rw [merge,decide_eq_false hs,unique_append,live_append,live_mask,stamp_live,hv]
  simp [Fits,h₂,hm,unique_mask,apart_mask,Truncation.vacant,support]
  exact support_card (output u t)

end Qatlib.Papers.LindbladSim16.MainResults.Timeline
