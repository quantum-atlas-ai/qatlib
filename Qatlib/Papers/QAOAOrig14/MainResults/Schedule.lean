/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Clauses

@[expose] public section

/-!
# Parallel depth and gate count of exact matrix circuits

Store a separate support for every gate. Only disjoint gates may
share a time slot. The clauses of Eq. (2) can run in serial even if
they overlap, whereas all of Eq. (4) fits into one slot.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

open Qatlib.Foundations.QueryWordCore.Circuit

namespace Schedule

variable {k d n : ℕ}

/-- A matrix gate and its proposed support. -/
abbrev Operation (V : Type) := Finset V × Matrix (V → Bool) (V → Bool) ℂ

/-- A legal slot consists of local unitary operations with pairwise
disjoint supports. Empty slots are allowed. -/
def Legal (k : ℕ) (L : List (Operation V)) : Prop :=
  L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    ∀ g ∈ L, g.1.card ≤ k ∧ g.2 ∈ unitaryGroup (V → Bool) ℂ ∧ ActsOn g.1 g.2

/-- Execute the listed operations of each slot before entering the next. -/
def word (L : List (List (Operation V))) : List (Step (V → Bool)) :=
  L.flatten.map fun g => .gate g.2

/-- The same list certifies locality, depth, total gate count and action. -/
structure Runs (k : ℕ) (L : List (List (Operation V)))
    (A : Matrix (V → Bool) (V → Bool) ℂ) (d n : ℕ) : Prop where
  /-- Operations may run in parallel inside each slot. -/
  valid : ∀ s ∈ L, Legal k s
  /-- Number of time slots. -/
  depth : L.length = d
  /-- Number of physical gates in the flattened execution. -/
  size : GateCount (word L) = n
  /-- Full action, including superpositions of arbitrary basis strings. -/
  run : ∀ x : (V → Bool) → ℂ, Run 1 (word L) x = A *ᵥ x

namespace Runs

variable {L M : List (List (Operation V))} {A B : Matrix (V → Bool) (V → Bool) ℂ}

/-- No circuit slots are needed for the identity. -/
theorem empty (k : ℕ) : Runs (V := V) k [] 1 0 0 :=
  ⟨by simp,rfl,rfl,by simp [word]⟩

/-- An arbitrary supported unitary takes one slot. -/
theorem single {S : Finset V} (hc : S.card ≤ k)
    (hu : A ∈ unitaryGroup (V → Bool) ℂ) (ha : ActsOn S A) :
    Runs k [[(S,A)]] A 1 1 := by
  refine ⟨?_,rfl,rfl,fun _ => rfl⟩
  intro s hs
  obtain rfl := List.mem_singleton.mp hs
  refine ⟨by simp,?_⟩
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact ⟨hc,hu,ha⟩

/-- Serial composition adds both costs and composes the state maps. -/
theorem append {e m : ℕ} (hl : Runs k L A d n) (hm : Runs k M B e m) :
    Runs k (L ++ M) (B * A) (d + e) (n + m) := by
  have he : word (L ++ M) = word L ++ word M := by simp [word]
  refine ⟨?_,by simp [hl.depth,hm.depth],?_,?_⟩
  · intro s hs
    exact (List.mem_append.mp hs).elim (hl.valid s) (hm.valid s)
  · rw [he,gateCount_append,hl.size,hm.size]
  · intro x
    rw [he,run_append,hl.run,hm.run,mulVec_mulVec]

/-- A legal schedule uses unitary matrix gates exclusively. -/
theorem physical (h : Runs k L A d n) :
    IsUnitaryCircuit (word L) ∧ QueryCount (word L) = 0 := by
  constructor
  · intro U hu
    obtain ⟨g,hg,he⟩ := List.mem_map.mp hu
    obtain ⟨s,hs,hg⟩ := List.mem_flatten.mp hg
    rw [← Step.gate.inj he]
    exact ((h.valid s hs).2 g hg).2.1
  · unfold word
    generalize L.flatten = gs
    induction gs with
    | nil => rfl
    | cons g gs ih => exact ih

end Runs

end Schedule

end Qatlib.Papers.QAOAOrig14.MainResults
