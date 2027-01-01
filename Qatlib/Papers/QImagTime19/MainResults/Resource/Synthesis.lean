/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.Resource.PhysicalGates
public import Qatlib.Papers.QImagTime19.MainResults.Resource.GateBudget
public import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.NoWorkTwoLevelSynthesis

/-!
# A gate list for any nonempty local QITE support

For an actual local unitary, the no-work construction gives a legal
single-qubit and CNOT implementation, including its action on arbitrary
inputs. The proof counts gates of that same implementation. This is an
existence and circuit-size statement for Eq. (36) of arXiv:1901.07653v3.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Synthesis

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open LocalSupport

variable {N : ℕ}
open Qatlib.Concepts.CircuitImpl.MultiControl
open SiteOrder PhysicalGates

variable {S : Finset (Fin N)} {V : Matrix (Reg N) (Reg N) ℂ}

/-- Native gate list with the exact operator and all gates legal. -/
def Implements (V : Matrix (Reg N) (Reg N) ℂ) (gs : List (ReflectionGate N)) : Prop :=
  reflectionLegal gs ∧ reflectionProgramMatrix gs = V

/-- The complete set of wires used at any given step is confined to S. -/
def Inside (S : Finset (Fin N)) (gs : List (ReflectionGate N)) : Prop :=
  ∀ g ∈ gs, reflectionGateWires g ⊆ S

/-- Count the actual CNOT instructions. Other instructions are unary. -/
def cnots (gs : List (ReflectionGate N)) : ℕ := (gs.filter Sum.isRight).length

/-- Each CNOT contributes one native gate to the total. -/
theorem cnots_le (gs : List (ReflectionGate N)) : cnots gs ≤ GateCount (reflectionCompile gs) :=
  (List.length_filter_le _ _).trans_eq (gateCount_reflectionCompile gs).symm

/-- Matrix equality follows from the synthesis theorem by evaluating on
the basis states, without presuming an optimizer. -/
theorem matrix_of_run (gs : List (ReflectionGate N))
    (hr : ∀ ψ : QState (Reg N), Run 1 (reflectionCompile gs) ψ = V *ᵥ ψ) :
    reflectionProgramMatrix gs = V := by
  ext x y
  have h := hr (Ket y)
  rw [run_reflectionCompile,ApplyGate] at h
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun h x

/-- A gate-level realization acts as the update in the original QITE
state convention, including on inputs entangled across the support cut. -/
theorem Implements.run {gs : List (ReflectionGate N)} (h : Implements V gs) (ψ : State (Reg N)) :
    Run 1 (reflectionCompile gs) ψ = ⇑(act V ψ) := by
  rw [run_reflectionCompile,h.2]
  rfl

/-- Place a no-work implementation of the common local unitary on the
selected physical wires. No additional qubit is used for any input. -/
theorem on_sites (hs : S.Nonempty) (hV : LocalUnitary (splitSites S) V) :
    ∃ gs : List (ReflectionGate N), Implements V gs ∧ Inside S gs ∧
      gs.length ≤ gateBudget S.card := by
  obtain ⟨U,hU,rfl⟩ := hV
  let A := relabelGate (compact S) U
  have hA : A ∈ Matrix.unitaryGroup (Reg S.card) ℂ :=
    (relabelGate_mem_unitaryGroup (compact S) U).mpr hU
  obtain ⟨gs,hg,hb,_,_,hr⟩ := known_unitary_no_work_actual_local_synthesis
    S.card (Finset.card_pos.mpr hs) A hA
  obtain ⟨hl,hi,_,_⟩ := program_spec S hg
  refine ⟨gs.map (place S),⟨hl,?_⟩,hi,?_⟩
  · rw [program_matrix,matrix_of_run gs hr]
    exact lift_relabel S U
  · rw [List.length_map]
    exact hb

/-- A single legal gate list certifies the support, query cost, native
gate budget, two-qubit budget, and full quantum-state transformation. -/
theorem exact (hs : S.Nonempty) (hV : LocalUnitary (splitSites S) V) :
    ∃ gs : List (ReflectionGate N),
      reflectionLegal gs ∧ Inside S gs ∧ QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) ≤ gateBudget S.card ∧ cnots gs ≤ gateBudget S.card ∧
      ∀ ψ : State (Reg N), Run 1 (reflectionCompile gs) ψ = ⇑(act V ψ) := by
  obtain ⟨gs,hg,hi,hb⟩ := on_sites hs hV
  have ht := (gateCount_reflectionCompile gs).trans_le hb
  exact ⟨gs,hg.1,hi,queryCount_reflectionCompile gs,ht,(cnots_le gs).trans ht,hg.run⟩

end Qatlib.Papers.QImagTime19.MainResults.Resource.Synthesis
