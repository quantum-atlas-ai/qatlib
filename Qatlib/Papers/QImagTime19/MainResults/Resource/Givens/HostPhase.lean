/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Compile
public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Schedule

@[expose] public section

/-!
# Applying the computed scalar program on a named host wire

A legal two-level program on zero local qubits has only phases.
Each phase is copied to both diagonal entries of an existing
one-qubit gate, preserving global phase on the whole register.
A zero-width host has no such wire, as in `EmptySupport.zero_width`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open SiteOrder PhysicalGates LocalSupport Synthesis

variable {N q : ℕ} {S : Finset (Fin N)} {V : Matrix (Reg N) (Reg N) ℂ}

/-- Extract the scalar instructions, copying each coefficient into a
diagonal gate. An empty support has no legal pair of distinct addresses. -/
def hostPhases (i : Fin N) : List (TwoLevelInstruction (Reg q)) → List (ReflectionGate N)
  | [] => []
  | .phase _ z :: ts => .inl (i,diagonal fun _ => z) :: hostPhases i ts
  | .pair _ _ _ :: ts => hostPhases i ts

private theorem phase_unitary {z : ℂ} (hz : star z * z = 1) :
    (diagonal fun _ : Bool => z) ∈ unitaryGroup Bool ℂ := by
  change (starRingEnd ℂ) z * z = 1 at hz
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply,hz]

private theorem phase_on_empty (i : Fin N) (x : Reg S.card) (z : ℂ) (hs : S = ∅) :
    reflectionGateMatrix (.inl (i,diagonal fun _ => z)) =
      lift (layout S) (twoLevelMatrix (.phase x z)) := by
  have hu : Subsingleton (Reg S.card) := by rw [hs,Finset.card_empty]; infer_instance
  have ht : twoLevelMatrix (.phase x z) = z • (1 : Matrix (Reg S.card) (Reg S.card) ℂ) := by
    ext a b
    rw [hu.elim a x,hu.elim b x]
    simp [twoLevelMatrix,Matrix.smul_apply]
  have hd : (diagonal fun _ : Bool => z) = z • (1 : Matrix Bool Bool ℂ) := by
    ext a b
    cases a <;> cases b <;> simp
  rw [hd, reflectionGateMatrix, EmptySupport.phase_matrix, ht, ← lift_one (layout S)]
  ext a b
  simp only [Matrix.smul_apply, lift, Matrix.of_apply]
  split <;> simp

/-- Empty support needs exactly one unary gate per instruction and
no further parameter arithmetic. The listed gates implement the
actual two-level program embedded into the full system. -/
theorem hostPhases_spec (i : Fin N) (hs : S = ∅)
    (ts : List (TwoLevelInstruction (Reg S.card))) (hl : ∀ g ∈ ts, twoLevelLegal g) :
    let gs := hostPhases i ts
    Implements (lift (layout S) (twoLevelProgram ts)) gs ∧ Inside {i} gs ∧
      gs.length = ts.length ∧ cnots gs = 0 := by
  induction ts with
  | nil =>
    simp [hostPhases,Implements,reflectionLegal,reflectionProgramMatrix,
      twoLevelProgram,lift_one,Inside,cnots]
  | cons g ts ih =>
    obtain ⟨hg,ht⟩ := List.forall_mem_cons.mp hl
    obtain ⟨⟨hl',he⟩,hi,hn,hc⟩ := ih ht
    cases g with
    | pair x y _ =>
      have hu : Subsingleton (Reg S.card) := by rw [hs,Finset.card_empty]; infer_instance
      exact (hg.1 (hu.elim x y)).elim
    | phase x z =>
      simp only [hostPhases, List.length_cons, hn]
      refine ⟨⟨?_,?_⟩,?_,?_⟩
      · intro g hg'
        rcases List.mem_cons.mp hg' with rfl | hh
        · exact phase_unitary hg
        · exact hl' _ hh
      · rw [reflectionProgramMatrix, he, phase_on_empty i x z hs, lift_mul, twoLevelProgram_cons]
      · intro g hg'
        rcases List.mem_cons.mp hg' with rfl | hh
        · exact Finset.Subset.refl _
        · exact hi _ hh
      · simpa [cnots] using! hc

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
