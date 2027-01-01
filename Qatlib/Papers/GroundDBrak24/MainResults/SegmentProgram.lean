/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.BondCZ

/-!
# Ordered products of addressed gate lists

The matrix products in Eqs. (49)–(51) of [GroundDBrak24] run in increasing
index order. The corresponding chronological list executes the last block
first. Both that order and the number of pair gates are tracked through
repetitions. Within a commuting layer the product realizes the evolution
of the sum exactly.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.SegmentProgram

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CostModels.Reflection (count pair count_append)
open Qatlib.Papers.GroundDBrak24.MainResults.BondCZ

variable {n m : ℕ}

/-- A matrix on a register with `n` qubits. -/
abbrev RegOp (n : ℕ) := Matrix (Reg n) (Reg n) ℂ

/-- Legality, CNOT count and action of one and the same gate list. -/
def Realizes (gs : List (ReflectionGate n)) (c : ℕ) (U : RegOp n) : Prop :=
  reflectionLegal gs ∧ count pair gs = c ∧ reflectionProgramMatrix gs = U

variable {gs hs : List (ReflectionGate n)} {c d : ℕ} {U V : RegOp n}

/-- Converting the program to controlled Z preserves its unitary and its
number of entangling gates. -/
theorem Realizes.cz (h : Realizes gs c U) :
    (∀ g ∈ translate gs, Legal g) ∧ czCount (translate gs) = c ∧ program (translate gs) = U := by
  obtain ⟨hl, he, hc, _⟩ := translate_spec h.1
  exact ⟨hl, hc.trans h.2.1, he.trans h.2.2⟩

/-- Chronological concatenation has the reverse matrix order. -/
theorem Realizes.append (hg : Realizes gs c U) (hh : Realizes hs d V) :
    Realizes (gs ++ hs) (c + d) (V * U) := by
  refine ⟨(reflectionLegal_append _ _).mpr ⟨hg.1, hh.1⟩, ?_, ?_⟩
  · rw [count_append, hg.2.1, hh.2.1]
  · rw [reflectionProgramMatrix_append, hg.2.2, hh.2.2]

/-- Compile a matrix product written in increasing index order. -/
def ordered (g : Fin m → List (ReflectionGate n)) : List (ReflectionGate n) :=
  (List.ofFn g).reverse.flatten

/-- An ordered product of `m` circuits, each with `c` pair gates. -/
theorem ordered_spec (g : Fin m → List (ReflectionGate n)) (A : Fin m → RegOp n)
    (h : ∀ i, Realizes (g i) c (A i)) :
    Realizes (ordered g) (m * c) (List.ofFn A).prod := by
  induction m with
  | zero => simp [Realizes, ordered, reflectionLegal, count, reflectionProgramMatrix]
  | succ m ih =>
    have hs := ih (fun i => g i.succ) (fun i => A i.succ) (fun i => h i.succ)
    unfold ordered at hs ⊢
    rw [List.ofFn_succ, List.reverse_cons, List.flatten_append, List.flatten_singleton,
      Nat.succ_mul, List.ofFn_succ, List.prod_cons]
    exact hs.append (h 0)

/-- Concatenate `M` identical physical segments. -/
def segments (M : ℕ) (gs : List (ReflectionGate n)) : List (ReflectionGate n) :=
  (List.replicate M gs).flatten

/-- Segment repetition raises the action to a power and charges all copies. -/
theorem Realizes.replicate (h : Realizes gs c U) (M : ℕ) :
    Realizes (segments M gs) (M * c) (U ^ M) := by
  induction M with
  | zero => simp [Realizes, segments, reflectionLegal, count, reflectionProgramMatrix]
  | succ M ih =>
    unfold segments at ih ⊢
    rw [List.replicate_succ, List.flatten_cons, Nat.succ_mul, Nat.add_comm, pow_succ]
    exact h.append ih

/-- An ordered product of commuting factors has no Trotter error. -/
theorem commuting_product (H : Fin m → RegOp n)
    (hc : ∀ i j, i ≠ j → Commute (H i) (H j)) (t : ℝ) :
    (List.ofFn (fun i => HamiltonianEvolution (H i) t)).prod =
      HamiltonianEvolution (∑ i, H i) t := by
  induction m with
  | zero => simp [HamiltonianEvolution]
  | succ m ih =>
    have hs := ih (fun i => H i.succ)
      (fun i j hij => hc _ _ (fun h => hij (Fin.succ_injective _ h)))
    have hsum : Commute (H 0) (∑ i : Fin m, H i.succ) :=
      Commute.sum_right _ _ _ (fun i _ => hc _ _ (Fin.succ_ne_zero i).symm)
    rw [List.ofFn_succ, List.prod_cons, hs, Fin.sum_univ_succ]
    unfold HamiltonianEvolution
    rw [smul_add, Matrix.exp_add_of_commute _ _ ((hsum.smul_left _).smul_right _)]

end Qatlib.Papers.GroundDBrak24.MainResults.SegmentProgram
