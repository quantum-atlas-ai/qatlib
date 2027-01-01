/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Timeline.Meet

@[expose] public section

/-!
# One ordered array supplies the conditional acceptance test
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

theorem fits (ht : keep u t) (y v : Fin h → Z) :
    Fits (output z s) (output u t) ↔
      Events.Unique (merge z s t y v) ∧ live (merge z s t y v) ≤ h := by
  by_cases hs : keep z s
  · exact fits_valid hs ht y v
  · exact fits_bad hs ht y v

theorem good_iff (s : Sample X r h) (x : Input Y r h) (y v : Fin h → Z) :
    good (output z s) u x ↔
      x.1.1 = true ∧ Present u x.1.2 ∧ Events.Unique (merge z s x.1.2 y v) ∧
      live (merge z s x.1.2 y v) ≤ h := by
  constructor
  · rintro ⟨⟨h₀,ht⟩,hf⟩
    exact ⟨h₀,((keep_iff u x.1.2 v).mp ht).2,(fits ht y v).mp hf⟩
  · rintro ⟨h₀,hp,h₁,h₂⟩
    have huv := ((unique_append _ _).mp h₁).2.1
    have ht := (keep_iff u x.1.2 v).mpr ⟨huv,hp⟩
    exact ⟨⟨h₀,ht⟩,(fits ht y v).mpr ⟨h₁,h₂⟩⟩

end Qatlib.Papers.LindbladSim16.MainResults.Timeline
