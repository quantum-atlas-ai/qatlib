/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Tables

@[expose] public section

/-!
# Polynomial gates per unit area for both unconditional and controlled samples
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Ordinary

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Label)
open Qatlib.Papers.LindbladSim16.MainResults.Native
  (width width_bound denseCost binary_size space_eq)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
open Qatlib.Papers.LindbladSim16.MainResults.Bitonic (ports)

variable {m q b h k u a n : ℕ}

def load (a u : ℕ) := 2*count u+3*table a

theorem independent (ha : width a ≤ Meters.size m q) (hu : level h ≤ u) (b : ℕ) :
    Proposal.sampleCost a b h ≤ area b h * (count u+2*table (letters m q)) := by
  rw [Proposal.sampleCost,Proposal.packetCost]
  have h₀ := count_cost hu (Nat.le_succ _) b
  have h₁ := letter_cost (show 1 ≤ Meters.size m q+1 by omega)
  have h₂ := letter_cost (ha.trans (Nat.le_succ _))
  have hh : h ≤ area b h := (Nat.le_succ _).trans (area_low b h).1
  linarith only [h₀,Nat.mul_le_mul (area_low b h).2.1 h₁,Nat.mul_le_mul hh h₂]

theorem jump (m q b : ℕ) (hu : level h ≤ u) :
    Proposal.jumpCost m b h ≤ area b h*load (letters m q) u := by
  have hw : width (Fintype.card (Option (Fin m))) ≤ Meters.size m q := Nat.le_add_right _ _
  have he := letter_cost (show 1 ≤ Meters.size m q+1 by omega)
  have hv : denseCost 1 ≤ area b h * table (letters m q) :=
    he.trans (Nat.le_mul_of_pos_left _ (area_one b h))
  rw [Proposal.jumpCost,load]
  linarith only [independent hw hu b,hv,Nat.zero_le (area b h*count u)]

theorem inner (m q b : ℕ) (hu : level h ≤ u) :
    Proposal.innerCost m q b h ≤ area b h*load (letters m q) u := by
  have hw : width (Fintype.card (Label m q)) ≤ Meters.size m q := Nat.le_add_left _ _
  have hc := count_cost hu le_rfl b
  have he : Proposal.markCost m q ≤ table (letters m q) := letter_cost (Nat.le_succ _)
  have hh : h ≤ area b h := (Nat.le_succ _).trans (area_low b h).1
  rw [Proposal.innerCost,load]
  linarith only [independent hw hu b,hc,Nat.mul_le_mul hh he]

theorem select (n m q : ℕ) :
    Meters.oneCost n m q ≤ (1+n)*table (letters m q) := by
  rw [Meters.oneCost,add_mul,one_mul]
  exact Nat.add_le_add (letter_cost (Nat.le_succ _))
    (Nat.mul_le_mul_left _ (letter_cost le_rfl))

end Qatlib.Papers.LindbladSim16.MainResults.Ordinary
