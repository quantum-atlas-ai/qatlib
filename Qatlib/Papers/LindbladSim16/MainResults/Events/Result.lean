/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Events.Readout

@[expose] public section

/-!
# One paid Boolean network for every test and every ordered output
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

theorem compute (hc : Constants A)
    {e : X ↪ Reg a} {x : I → Fin n → Event (2^b) X}
    (hv : fields (code e b) x ⊆ A)
    (hl : n ≤ ports d) (hh : h ≤ ports d) (o : Fin (2^b)) (z : X) :
    Net A (flags x h ∪ fields e (fun i => readout hl hh o z (x i))) (price a b d h) := by
  let u := fun i => pad hl o z (x i)
  let v := fun i => Bitonic.sort key d (u i)
  let B := A ∪ fields (code e b) v
  have h₀ := (sorted_fields e u).left (pad_fields hc hl o z hv)
  have hb : Constants B := hc.mono Set.subset_union_left
  have hs (i : I) : Monotone (fun j => key (v i j)) := Bitonic.sorted key d (u i)
  have hf : fields (code e b) v ⊆ B := Set.subset_union_right
  have h₁ : Has B (fun i => decide (Unique (x i))) (scanCost b (ports d)) := by
    refine (scan hb hf hs).iff fun i => ?_
    simp only [decide_eq_true_eq,v,u,unique_sort,pad_unique]
  have h₂ : Has B (fun i => decide (live (x i) ≤ h)) 1 := by
    refine (cutoff hb hf hs h).iff fun i => ?_
    simp only [decide_eq_true_eq,v,u,live_sort,pad_live]
  have he : Net B (flags x h) (scanCost b (ports d)+1) := by
    refine (Net.both h₁ h₂).right ?_
    intro x hx
    simpa only [flags,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_union] using hx
  exact h₀.chain (he.both (out_fields hb hf z hh))

end Qatlib.Papers.LindbladSim16.MainResults.Events
