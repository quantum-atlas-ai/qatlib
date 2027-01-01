/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.ControlAction
public import Qatlib.Papers.ImagDBrak24.MainResults.PairedPhase

/-!
# Relative-phase moves on conditionally clean controls

We use the conditional-workspace construction cited as Ref. [142] in
Appendix V A of [GluzaEtAl2024ImagDBrak]. The borrowed target is one
only under the required condition. Its relative sign on all other
branches is retained until the inverse computation. No measurement
occurs on a conditionally clean input wire.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.BorrowedMoves

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli FinalControl ControlAction

variable {N : ℕ}
open PairedPhase

/-- Two controls and a borrowed target in one conditional update. -/
structure Move (N : ℕ) where
  /-- First control of the relative Toffoli. -/
  a : Fin N
  /-- Second control of the relative Toffoli. -/
  b : Fin N
  /-- The conditionally clean input used as a temporary target. -/
  u : Fin N

/-- The native gates perform a relative CCX followed by X on the borrowed bit. -/
def Move.word (s : Move N) : List (Instruction N) :=
  margolus s.a s.b s.u ++ [.x s.u]

/-- The classical reversible update, with no promise on the borrowed bit. -/
def Move.change (s : Move N) (x : Reg N) : Reg N :=
  Function.update x s.u (!(x s.u ^^ (x s.a && x s.b)))

/-- This sign matters when the borrowed site was not actually zero. -/
def Move.sign (s : Move N) (x : Reg N) : ℂ :=
  if x s.a && !x s.b && x s.u then -1 else 1

/-- A gate plan uses only wires in `sites` and each update has three distinct sites. -/
def Safe (ms : List (Move N)) (sites : List (Fin N)) : Prop :=
  ∀ s ∈ ms, s.a ∈ sites ∧ s.b ∈ sites ∧ s.u ∈ sites ∧
    s.a ≠ s.b ∧ s.a ≠ s.u ∧ s.b ≠ s.u

/-- Native Clifford and T realization of all moves in order. -/
def word (ms : List (Move N)) : List (Instruction N) := ms.flatMap Move.word

/-- Classical part of their basis permutation. -/
def update : List (Move N) → Reg N → Reg N
  | [], x => x
  | s :: ms, x => update ms (s.change x)

/-- A native update includes the relative sign on any dirty basis input. -/
theorem move_basis (s : Move N) (ha : s.a ≠ s.u) (hb : s.b ≠ s.u) (x : Reg N) :
    ApplyGate (effect (emit s.word)) (Ket x) = s.sign x • Ket (s.change x) := by
  have h : emit s.word = relative s.a s.b s.u ++ emit [.x s.u] := by
    simp [Move.word, relative, emit]
  rw [h]
  rw [effect_append, applyGate_mul, relative_basis ha hb, reflectionApplyGate_smul,
    flip_basis, Function.update_self, Function.update_idem]
  rfl

/-- Each update contributes four T and three CZ gates. -/
theorem word_cost {ms : List (Move N)} {sites : List (Fin N)} (h : Safe ms sites) :
    Costs (emit (word ms)) (4*ms.length) (3*ms.length) 0 0 := by
  induction ms with
  | nil => exact empty_cost
  | cons s ms ih =>
    obtain ⟨_,_,_,_,ha,hb⟩ := h s List.mem_cons_self
    have ht := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
    have hw := ((relative_cost ha hb).append (flip_cost s.u)).append ht
    rw [List.length_cons, Nat.mul_succ, Nat.mul_succ, Nat.add_comm _ 4, Nat.add_comm _ 3]
    rw [word, List.flatMap_cons, Move.word, emit, List.map_append, List.map_append]
    exact hw

/-- No move changes any wire outside its specified support. -/
theorem unchanged {ms : List (Move N)} {sites : List (Fin N)} (h : Safe ms sites)
    {i : Fin N} (hi : i ∉ sites) (x : Reg N) : update ms x i = x i := by
  induction ms generalizing x with
  | nil => rfl
  | cons s ms ih =>
    have hu : i ≠ s.u := fun he => hi (he.symm ▸ (h s List.mem_cons_self).2.2.1)
    rw [update, ih (fun m hm => h m (List.mem_cons_of_mem _ hm)), Move.change,
      Function.update_of_ne hu]

/-- Every assignment to an external target sees the same accumulated
complex scalar. No zero initialization of the borrowed sites is assumed. -/
theorem common_sign {ms : List (Move N)} {sites : List (Fin N)} (h : Safe ms sites)
    {t : Fin N} (ht : t ∉ sites) (x : Reg N) :
    ∃ c : ℂ, ∀ z : Bool,
      ApplyGate (effect (emit (word ms))) (Ket (Function.update x t z)) =
        c • Ket (Function.update (update ms x) t z) := by
  induction ms generalizing x with
  | nil =>
    refine ⟨1, ?_⟩
    intro z
    exact (applyGate_one _).trans (one_smul ℂ _).symm
  | cons s ms ih =>
    obtain ⟨hai,hbi,hui,_,ha,hb⟩ := h s List.mem_cons_self
    have hat : s.a ≠ t := fun he => ht (he ▸ hai)
    have hbt : s.b ≠ t := fun he => ht (he ▸ hbi)
    have hut : s.u ≠ t := fun he => ht (he ▸ hui)
    obtain ⟨c,hc⟩ := ih (fun m hm => h m (List.mem_cons_of_mem _ hm)) (s.change x)
    refine ⟨s.sign x * c,?_⟩
    intro z
    have hs : s.sign (Function.update x t z) = s.sign x := by
      rw [Move.sign, Function.update_of_ne hat, Function.update_of_ne hbt, Function.update_of_ne hut]
      rfl
    have hu : s.change (Function.update x t z) = Function.update (s.change x) t z := by
      rw [Move.change, Function.update_of_ne hut, Function.update_of_ne hat,
        Function.update_of_ne hbt, Function.update_comm hut.symm]
      rfl
    have hw : emit (word (s :: ms)) = emit s.word ++ emit (word ms) := by
      simp [word, emit]
    rw [hw, effect_append, applyGate_mul, move_basis _ ha hb, hs, hu,
      reflectionApplyGate_smul, hc, smul_smul, update]

end Qatlib.Papers.ImagDBrak24.MainResults.BorrowedMoves
