/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.HostPhase

@[expose] public section

/-!
# Native execution on the specified sites of a local update

The site enumeration is fixed by `SiteOrder.numbering`. It is part
of the wire layout, independent of the numerical matrix data. Given
the two-level list, `placeWord` computes all new real parameters and
emits gates on these sites. On an empty support the phase is copied
to a named host wire.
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

/-- Select native parameters for the given word and address its
elementary gates on the full system. -/
def placeWord (i : Fin N) (S : Finset (Fin N)) (ts : List (TwoLevelInstruction (Reg S.card))) :
    DenseElimination.Run (List (ReflectionGate N)) :=
  if h : S.Nonempty then
    (nativeWord (Finset.card_pos.mpr h) ts).bind fun gs => ⟨gs.map (place S),0⟩
  else ⟨hostPhases i ts,0⟩

/-- Word-level correctness and costs for an arbitrary legal program,
without workspace or restrictions on the environment state. -/
theorem placeWord_spec (i : Fin N) (ts : List (TwoLevelInstruction (Reg S.card)))
    (hl : ∀ g ∈ ts, twoLevelLegal g) :
    let r := placeWord i S ts
    Implements (lift (layout S) (twoLevelProgram ts)) r.value ∧
      Inside (EmptySupport.physical i S) r.value ∧
      r.value.length ≤ perInstruction S.card * ts.length ∧
      r.work ≤ 529*(S.card-1) * ts.length ∧
      (S = ∅ → r.value.length = ts.length ∧ cnots r.value = 0) := by
  by_cases hs : S.Nonempty
  · rw [placeWord, dite_eq_left hs, EmptySupport.physical, ite_eq_left hs]
    obtain ⟨⟨hg,he⟩,hn,hw⟩ := nativeWord_spec (Finset.card_pos.mpr hs) ts hl
    obtain ⟨hl',hi,-,-⟩ := program_spec S hg
    exact ⟨⟨hl',(program_matrix S _).trans (congrArg (lift (layout S)) he)⟩, hi,
      (List.length_map _).trans_le hn, hw, fun h => (hs.ne_empty h).elim⟩
  · rw [placeWord, dite_eq_right hs, EmptySupport.physical, ite_eq_right hs]
    obtain ⟨hg,hi,hn,hc⟩ := hostPhases_spec i (Finset.not_nonempty_iff_eq_empty.mp hs) ts hl
    have hp : 1 ≤ perInstruction S.card := by unfold perInstruction; omega
    exact ⟨hg,hi,hn.trans_le (Nat.le_mul_of_pos_left _ hp),Nat.zero_le _,fun _ => ⟨hn,hc⟩⟩

/-- Compile the given local matrix in the host register convention.
Use `compileSites_lift` to supply only its local block. -/
def compileSites (i : Fin N) (S : Finset (Fin N)) (V : Matrix (Reg N) (Reg N) ℂ) :
    DenseElimination.Run (List (ReflectionGate N)) :=
  (plan S V).bind (placeWord i S)

/-- The compiler can operate on just the local entries. The full
matrix and the local input yield identical gates and arithmetic. -/
theorem compileSites_lift (i : Fin N) (S : Finset (Fin N)) (U : Matrix (S → Bool) (S → Bool) ℂ) :
    compileSites i S (lift (splitSites S) U) =
      (decompose (relabelGate (compact S) U)).bind (placeWord i S) := by
  rw [compileSites, plan_lift]

/-- Joint bound for the computed list, the actual matrix and the
precise two-level program it realizes. Both the elimination and
the control parameters are included in `r.work`. -/
theorem compileSites_spec (i : Fin N) (hV : LocalUnitary (splitSites S) V) :
    let d := plan S V
    let r := compileSites i S V
    Implements V r.value ∧ Inside (EmptySupport.physical i S) r.value ∧
    r.value.length ≤ gateBound S.card ∧ r.work ≤ workBound S.card ∧
    Implements (lift (layout S) (twoLevelProgram d.value)) r.value ∧
    (∀ g ∈ d.value, twoLevelLegal g) ∧
    r.work = d.work + (placeWord i S d.value).work ∧
    r.value.length ≤ perInstruction S.card * d.value.length ∧
    (S = ∅ → r.value.length = 1 ∧ cnots r.value = 0) := by
  obtain ⟨hl,he,hn,hw⟩ := plan_spec hV
  obtain ⟨hu,hi,hg,hp,hz⟩ := placeWord_spec (S := S) i _ hl
  have hk : (plan S V).value.length = factorCount S.card := hn
  intro d r
  refine ⟨⟨hu.1, hu.2.trans he⟩, hi, ?_, ?_, hu, hl, rfl, hg, ?_⟩
  · rw [gateBound, ← hk]
    exact hg
  · rw [workBound, ← hk]
    exact Nat.add_le_add hw hp
  · intro hs
    have h₁ : (plan S V).value.length = 1 := hk.trans (by simp [hs,factorCount])
    exact ⟨(hz hs).1.trans h₁, (hz hs).2⟩

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
