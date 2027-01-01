/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.Pivot

@[expose] public section

/-!
# An explicit one- and two-wire program for each Fourier phase

The pivot is the first element of a finite enumeration of the
nonempty support. All other wires are used once in each direction.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Gates

open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit

variable {V : Type} [DecidableEq V] [Fintype V] (a γ : ℝ) (t : V)

/-- Compute parity on t, rotate it, then uncompute the parity. -/
def gather : List V → List (Step (V → Bool))
  | [] => [.gate (phase a γ {t})]
  | c :: cs => ([.gate (control c t)] ++ gather cs) ++ [.gate (control c t)]

/-- Exact gate count and matrix action for an explicit pivot. -/
theorem gather_spec (cs : List V) (hn : cs.Nodup) (ht : t ∉ cs) :
    Implements (insert t cs.toFinset) (gather a γ t cs)
      (phase a γ (insert t cs.toFinset)) (2*cs.length+1) := by
  induction cs with
  | nil => simpa [gather] using pivot a γ t
  | cons c cs ih =>
    obtain ⟨hc,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨htc,ht⟩ := not_or.mp (by simpa only [List.mem_cons] using ht)
    let S := insert t cs.toFinset
    have hx : c ∉ S := by simp [S,hc,(Ne.symm htc)]
    have h₁ := (control_spec c t (Ne.symm htc)).widen (T' := insert c S)
      (by simp [Finset.insert_subset_iff,S])
    have h₂ := (ih hn ht).widen (Finset.subset_insert c S)
    have h := (h₁.append h₂).append h₁
    rw [insert_phase a γ hx (Finset.mem_insert_self t cs.toFinset)] at h
    rw [gather,List.toFinset_cons,Finset.insert_comm t c,List.length_cons,
      show 2*(cs.length+1)+1 = 1+(2*cs.length+1)+1 by omega]
    exact h

/-- Read the head of the list from the given enumeration. -/
def listed : List V → List (Step (V → Bool))
  | [] => []
  | u :: cs => gather a γ u cs

/-- One pass through the support list gives exactly 2r−1 gates
for r distinct variables, as long as at least one is present. -/
theorem listed_spec (w : List V) (hw : w ≠ []) (hn : w.Nodup) :
    Implements w.toFinset (listed a γ w) (phase a γ w.toFinset) (2*w.length-1) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons u cs =>
    obtain ⟨ht,hs⟩ := List.nodup_cons.mp hn
    rw [listed,List.toFinset_cons,List.length_cons,show 2*(cs.length+1)-1 = 2*cs.length+1 by omega]
    exact gather_spec a γ u cs hs ht

/-- The support itself supplies a duplicate-free enumeration. -/
theorem parity_spec {S : Finset V} (hs : S.Nonempty) :
    Implements S (listed a γ S.toList) (phase a γ S) (2*S.card-1) := by
  have h : S.toList ≠ [] := by simpa using hs.ne_empty
  simpa only [Finset.toList_toFinset,Finset.length_toList] using
    listed_spec a γ S.toList h S.nodup_toList

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Gates
