/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Trimming
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-!
# Compiling commuting local Hamiltonian terms

Each term supplies one exact matrix gate on at most two sites.
Apply the gates of a commuting block in any duplicate-free order.
Use the library's circuit execution, unitarity, query and gate
counts. The vocabulary is continuous and the counts do not model
finite-precision decomposition.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message
open Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}
    {S T' : Finset V} {A B : Matrix (V → Bool) (V → Bool) ℂ}
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath (ApplyGate)

/-- One list certifies its support, physical action and costs. -/
structure Implements (S : Finset V) (W : List (Step (V → Bool)))
    (M : Matrix (V → Bool) (V → Bool) ℂ) (n : ℕ) : Prop where
  /-- Each explicit gate is unitary. -/
  unitary : IsUnitaryCircuit W
  /-- The program contains no oracle operations. -/
  queries : QueryCount W = 0
  /-- Number of exact matrix gates. -/
  gates : GateCount W = n
  /-- Each gate acts on at most two of the specified sites. -/
  support : ∀ U, Step.gate U ∈ W → ∃ s ⊆ S, s.card ≤ 2 ∧ ActsOn s U
  /-- Full execution identity on arbitrary inputs. -/
  run : ∀ ψ : (V → Bool) → ℂ, Run 1 W ψ = M *ᵥ ψ

namespace Implements

variable {L W : List (Step (V → Bool))} {n m : ℕ}

theorem empty (S : Finset V) : Implements S [] 1 0 :=
  ⟨isUnitaryCircuit_nil,rfl,rfl,by simp,by simp⟩

theorem single (hu : A ∈ unitaryGroup (V → Bool) ℂ)
    (h : ∃ s ⊆ S, s.card ≤ 2 ∧ ActsOn s A) : Implements S [.gate A] A 1 := by
  refine ⟨by simp [hu],rfl,rfl,?_,fun _ => rfl⟩
  intro U hU
  obtain rfl := Step.gate.inj (List.mem_singleton.mp hU)
  exact h

theorem widen (h : Implements S W A n) (hs : S ⊆ T') : Implements T' W A n := by
  refine ⟨h.unitary,h.queries,h.gates,?_,h.run⟩
  intro U hu
  obtain ⟨s,h₁,h₂,h₃⟩ := h.support _ hu
  exact ⟨s,h₁.trans hs,h₂,h₃⟩

theorem append (ha : Implements S L A n) (hb : Implements S W B m) :
    Implements S (L ++ W) (B * A) (n+m) := by
  refine ⟨(isUnitaryCircuit_append _ _).mpr ⟨ha.unitary,hb.unitary⟩,?_,?_,?_,?_⟩
  · rw [queryCount_append,ha.queries,hb.queries]
  · rw [gateCount_append,ha.gates,hb.gates]
  · exact fun U hu => (List.mem_append.mp hu).elim (ha.support U) (hb.support U)
  · intro ψ
    rw [run_append,ha.run,hb.run,Matrix.mulVec_mulVec]

end Implements

variable {I : Type}

/-- Exponentiate each term in its scheduled order. -/
def blockWord (F : I → Matrix (V → Bool) (V → Bool) ℂ) (t : ℝ) (order : List I) :
    List (Step (V → Bool)) :=
  order.map fun i => .gate (evolve t (F i))

/-- A commuting block needs exactly one gate for each scheduled
term. Any ordering of its finite index set works. -/
theorem block_spec [DecidableEq I] (F : I → Matrix (V → Bool) (V → Bool) ℂ) (t : ℝ)
    (order : List I) (hn : order.Nodup) (hh : ∀ i, (F i)ᴴ = F i)
    (hc : ∀ i j, Commute (F i) (F j))
    (hs : ∀ i ∈ order, ∃ s ⊆ S, s.card ≤ 2 ∧ ActsOn s (F i)) :
    Implements S (blockWord F t order) (evolve t (∑ i ∈ order.toFinset, F i)) order.length := by
  induction order with
  | nil =>
    simpa [evolve,NormedSpace.exp_zero,blockWord] using! Implements.empty S
  | cons i is ih =>
    obtain ⟨hi,hni⟩ := List.nodup_cons.mp hn
    have htail := ih hni (fun j hj => hs _ (List.mem_cons_of_mem _ hj))
    obtain ⟨s,h₁,h₂,h₃⟩ := hs i List.mem_cons_self
    have hhead := Implements.single (evolve_unitary t (hh i))
      (S := S) ⟨s,h₁,h₂,h₃.evolution t⟩
    have he := Commute.sum_right is.toFinset F (F i) (fun j _ => hc i j)
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi),
      add_comm (F i),evolve_add t he.symm,List.length_cons,Nat.add_comm is.length]
    exact hhead.append htail

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
