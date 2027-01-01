/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Events.Pad

@[expose] public section

/-!
# Simultaneously obtaining the live-count, uniqueness and payload tests
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Events

open Qatlib.Papers.LindbladSim16.MainResults

variable {I X Y : Type} {n r h k b d g : ℕ}

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (bits Net Signals)
open Qatlib.Papers.LindbladSim16.MainResults.Native (digit pair space)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (timeCode)
open Qatlib.Papers.LindbladSim16.MainResults.Bitonic (fields ports Compares)
variable {a : ℕ} {A : Signals I}

open scoped Classical
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small lookup)

/-- Predicates on the original record, evaluated by the sorted-array scan. -/
def flags (x : I → Fin n → Event r X) (h : ℕ) : Signals I :=
  {fun i => decide (Unique (x i)),fun i => decide (live (x i) ≤ h)}

/-- Price of one full network and its final scan, including the blank
test and the conditional payload at every requested output. -/
def price (a b d h : ℕ) :=
  ports d*d^2*compareCost a b + ((scanCost b (ports d)+1) + h*(a*3))

theorem out_fields (hc : Constants A) {e : X ↪ Reg a} {x : I → Fin n → Event (2^b) X}
    (hv : fields (code e b) x ⊆ A) (z : X) (hh : h ≤ n) :
    Net A (fields e (fun i (j : Fin h) => label z (x i (j.castLE hh)))) (h*(a*3)) := by
  have he (j : Fin h) := (Bitonic.read (code e b) x (j.castLE hh)).trans hv
  have hm (j : Fin h) : Net A
      (bits (fun i => e (label z (x i (j.castLE hh))))) (a*3) :=
    Boolean.mux (x:=fun i => (x i (j.castLE hh)).2.2) (y:=fun _ => z)
      (flag (he j)) (payload (he j)) (Boolean.constant_bits hc _)
  have ht := Net.all _ hm
  rw [Fintype.card_fin] at ht
  exact ht

/-- Collect the chronological payloads from a padded array. -/
def readout (hl : n ≤ ports d) (hh : h ≤ ports d) (o : Fin r) (z : X)
    (x : Fin n → Event r X) (j : Fin h) :=
  label z (Bitonic.sort key d (pad hl o z x) (j.castLE hh))

theorem readout_eq [DecidableEq X] (hl : n ≤ ports d) (hh : h ≤ ports d)
    (o : Fin r) (z : X) {x : Fin n → Event r X} {a : Small z r h}
    (hu : Unique x) (hc : Covers x a) (i : Fin h) :
    readout hl hh o z x i = lookup a i :=
  lookup_eq hh ((pad_unique hl o z x).mpr hu) (pad_covers hl o z hc) _

end Qatlib.Papers.LindbladSim16.MainResults.Events
