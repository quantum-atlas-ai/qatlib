/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.NamedGates.Conversion

@[expose] public section

/-!
# Gate-by-gate conversion with the same ordered matrix entries
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.NamedGates

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W A : Type} [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A]
  {n b N : ℕ}

private theorem prepend (s : Step W A) (u : Program W A n) :
    matrix (Fin.cons s u) = s.place * matrix u := by
  rw [matrix]
  simp only [Fin.cons_zero,Fin.cons_succ]

/-- Append a gate in matrix multiplication order. -/
theorem append (u : Program W A n) (s : Step W A) :
    ∃ v : Program W A (n+1), matrix v = matrix u * s.place := by
  induction n with
  | zero =>
    refine ⟨Fin.cons s u,?_⟩
    rw [prepend,matrix,Matrix.mul_one,Matrix.one_mul]
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih (fun i : Fin n => u i.succ)
    refine ⟨Fin.cons (u 0) q,?_⟩
    rw [prepend,hq,←Matrix.mul_assoc,matrix]

variable {w : Fin N ≃ W ⊕ A} {d : Config W A ≃ Reg N}
  (hd : Covers w d)

include hd

theorem conversion (hn : 2 ≤ N) (gs : List (ReflectionGate N)) (hl : reflectionLegal gs) :
    ∃ u : Program W A gs.length, ∀ x y, matrix u x y =
      reflectionProgramMatrix gs (d x) (d y) := by
  induction gs with
  | nil =>
    refine ⟨fun i => Fin.elim0 i,fun x y => ?_⟩
    simp [matrix,reflectionProgramMatrix,Matrix.one_apply,d.injective.eq_iff]
  | cons g gs ih =>
    obtain ⟨s,hs⟩ := one hd hn g (hl _ List.mem_cons_self)
    obtain ⟨u,hu⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    obtain ⟨v,hv⟩ := append u s
    refine ⟨v,fun x y => ?_⟩
    rw [hv,reflectionProgramMatrix,Matrix.mul_apply,Matrix.mul_apply,← d.sum_comp
      (fun j => reflectionProgramMatrix gs (d x) j * reflectionGateMatrix g j (d y))]
    simp only [hu,hs]

end Qatlib.Papers.LindbladSim16.MainResults.NamedGates
