/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Schedule

@[expose] public section

/-!
# Physical realization of each QAOA block

Compile the two products of exponentials in Eqs. (2) and (4) into
a time schedule. In particular no two X rotations use a common wire.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

open Qatlib.Foundations.QueryWordCore.Circuit
open Schedule

namespace Clauses

variable (C : Clauses V I) {k : ℕ}

/-- Schedule a possibly overlapping family of clause phases in serial. -/
def serial (γ : ℝ) (order : List I) : List (List (Operation V)) :=
  order.map fun i => [(C.wires i,evolve γ (driver (C.score i)))]

variable [DecidableEq I]

omit [Fintype I] in
/-- Exponentials on all predicates in an arbitrary duplicate-free list
compose to the phase for their sum. The list itself counts both costs. -/
theorem serial_runs (γ : ℝ) (order : List I) (hn : order.Nodup)
    (hk : ∀ i, (C.wires i).card ≤ k) :
    Runs k (C.serial γ order) (evolve γ (∑ i ∈ order.toFinset, driver (C.score i)))
      order.length order.length := by
  induction order with
  | nil =>
    simpa [serial,evolve,NormedSpace.exp_zero] using! Runs.empty (V := V) k
  | cons i is ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
    have ha := Runs.single (hk i) (evolve_unitary γ (driver_hermitian (C.score i)))
      ((C.driver_local i).evolution γ)
    have hc := Commute.sum_right is.toFinset (fun j => driver (C.score j))
      (driver (C.score i)) (fun _ _ => diagonal_comm _ _)
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi),
      add_comm (driver (C.score i)),evolve_add γ hc.symm,List.length_cons,Nat.add_comm is.length]
    exact ha.append (ih ht)

/-- Equation (2) on the entire clause set, including multiplicities of
equal predicates with different indices. -/
theorem cost_runs (γ : ℝ) (hk : ∀ i, (C.wires i).card ≤ k) :
    Runs k (C.serial γ Finset.univ.toList) (evolve γ (driver C.cost))
      (Fintype.card I) (Fintype.card I) := by
  rw [C.driver_sum]
  simpa only [Finset.toList_toFinset,Finset.length_toList,Finset.card_univ] using!
    C.serial_runs γ Finset.univ.toList Finset.univ.nodup_toList hk

end Clauses

namespace Schedule

/-- A single time slot with one X rotation on every wire. -/
def mixing (V : Type) [DecidableEq V] [Fintype V] (β : ℝ) : List (List (Operation V)) :=
  [Finset.univ.toList.map fun v : V => ({v},evolve β (bitX v))]

/-- One mixer costs one slot and exactly one gate per qubit. -/
theorem mixing_runs {k : ℕ} (hk : 1 ≤ k) (β : ℝ) :
    Runs k (mixing V β) (evolve β (mixer V)) 1 (Fintype.card V) := by
  have he : word (mixing V β) = mixerWord β Finset.univ := by
    simp [word,mixing,mixerWord,blockWord,List.map_map,Function.comp_def]
  have hs := mixerWord_spec β (Finset.univ : Finset V)
  refine ⟨?_,rfl,by rw [he,hs.gates,Finset.card_univ],?_⟩
  · intro s h
    obtain rfl := List.mem_singleton.mp h
    constructor
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun {u v} (h : u ≠ v) => by simp [h])
        (Finset.univ : Finset V).nodup_toList
    · intro g hg
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hg
      exact ⟨by simpa using hk,evolve_unitary β (bitX_hermitian v),
        (ActsOn.on_x (Finset.mem_singleton_self v)).evolution β⟩
  · intro x
    rw [he,hs.run]
    rfl

end Schedule

end Qatlib.Papers.QAOAOrig14.MainResults
