/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Timeline.Cover
public import Qatlib.Papers.LindbladSim16.MainResults.Meters.Selection

@[expose] public section

/-!
# The actual Lindblad records in multiplication order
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

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Label zeroLabel)
open Qatlib.Papers.LindbladSim16.MainResults.Conditional
  (Jump Record Marked purifier path good)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (bypass)
open Qatlib.Papers.LindbladSim16.MainResults.Meters (Letter Outputs Ordered)
open Qatlib.Papers.LindbladSim16.MainResults.Bitonic (ports)

set_option synthInstance.maxSize 4096

/-- One depth works for both the jump encodings and the entire joint
array, with an extra inactive port even for the empty case. -/
def level (h : ℕ) := Nat.clog 2 (h+h+1)

theorem capacity (h : ℕ) : h+h ≤ ports (level h) := by
  rw [Bitonic.ports_eq,level]
  exact (Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _)

theorem available (h : ℕ) : h ≤ ports (level h) :=
  (Nat.le_add_right h h).trans (capacity h)

/-- Jump records without their conditional marks. -/
def jumps (p : Jump m r h) :=
  stamp p.2 (fun i => (p.2.2 i).2)

/-- Unsorted active and inactive records from both arrays. -/
def events (x : Record m q r h) :=
  both none x.1.2 x.2

/-- The chronological output carried by the binary readout table. -/
def outputs (m q h : ℕ) (o : Fin r) : Outputs m q r h :=
  fun x i => Events.readout (capacity h) (available h) o (bypass m q) (events x) i.rev

theorem ordered (m q h : ℕ) (o : Fin r) : Ordered (outputs m q h o) := by
  intro x hp hx i
  exact Events.readout_eq (capacity h) (available h) o (bypass m q)
    ((fields_iff _ _).mp hx).2.2.1 (covers hp.2 hx) i.rev

theorem jumps_iff (p : Jump m r h) :
    keep none p.2 ↔ Events.Unique (jumps p) ∧ Present none p.2 :=
  keep_iff _ _ _

theorem events_iff (x : Record m q r h) :
    good (purifier x.1) (zeroLabel m q) x.2 ↔
      x.2.1.1 = true ∧ Present (zeroLabel m q) x.2.1.2 ∧
        Events.Unique (events x) ∧ live (events x) ≤ h :=
  fields_iff _ _

end Qatlib.Papers.LindbladSim16.MainResults.Timeline
