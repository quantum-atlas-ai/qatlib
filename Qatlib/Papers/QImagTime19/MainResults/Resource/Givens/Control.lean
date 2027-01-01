/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Single
public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Borrow
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Numerical parameters and gate lists for many controls

This specializes the no-work-qubit construction in
`NoWorkTwoLevelSynthesis` [BarencoEtAl1995] to the computed root
and six-gate tables. Only the smaller prefix recurses. At each
step the toggle table is independent of the input matrix, and its
borrowed bit is the target itself. The conjugate transpose of the
six-gate table is used in the second controlled operation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab

open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CircuitImpl.MultiControl

variable {N : ℕ} {m : ℕ} {c w : ℕ → Fin N} {s t : Fin N}
variable {U : Matrix Bool Bool ℂ}

/-- Reverse the table and conjugate its complex entries. Charge one
real negation per single-qubit matrix entry. -/
def adjoint (gs : List (ReflectionGate N)) : DenseElimination.Run (List (ReflectionGate N)) :=
  ⟨reflectionAdjoint gs, (gs.map fun g => match g with
    | .inl _ => 4
    | .inr _ => 0).sum⟩

theorem adjoint_single_work (c t : Fin N) (U : Matrix Bool Bool ℂ) :
    (adjoint (single c t U).value).work = 16 := rfl

/-- Compute the complete gate list from the controls, target and
entries of the requested unitary. Unused control indices can have
arbitrary values. -/
def control (c : ℕ → Fin N) (t : Fin N) :
    ℕ → Matrix Bool Bool ℂ → DenseElimination.Run (List (ReflectionGate N))
  | 0, U => ⟨[.inl (t,U)],0⟩
  | j+1, U =>
    if j = 0 then single (c 0) t U else
    (Qubit.root U).bind fun V =>
    (single (c j) t V).bind fun vs =>
    (adjoint vs).bind fun ds =>
    (control c t j V).bind fun rs =>
      let xs := toggle c t (c j) j
      ⟨vs ++ xs ++ ds ++ xs ++ rs,0⟩

/-- Each additional control costs at most 96 for the root, 417
for the single control and 16 for its adjoint. -/
theorem control_work (c : ℕ → Fin N) (t : Fin N) (m : ℕ) (U : Matrix Bool Bool ℂ) :
    (control c t m U).work ≤ 529*m := by
  induction m generalizing U with
  | zero => rw [control]
  | succ j ih =>
    have hr := Qubit.root_work U
    have hs := single_work (c j) t (Qubit.root U).value
    have hi := ih (Qubit.root U).value
    rw [control]
    split
    · exact (single_work _ _ _).trans (by omega)
    dsimp only [DenseElimination.Run.bind]
    rw [adjoint_single_work]
    omega

/-- The same computed list is legal, has quadratic length in the
number of controls, and acts coherently for either value of the
borrowed target. The semantics do not require a clean bit. -/
theorem control_spec (hc : Set.InjOn c (Set.Iio m)) (hct : ∀ i < m, c i ≠ t)
    (hU : U ∈ unitaryGroup Bool ℂ) :
    let gs := (control c t m U).value
    reflectionLegal gs ∧ gs.length ≤ 256*(m+1)^2 ∧
      ∀ (x : Reg N) (φ : QState Bool),
        Run 1 (reflectionCompile gs) (multiWireState t x φ) =
          multiWireState t x (ApplyGate (if noWorkPrefixAnd (fun i => x (c i)) m then U else 1) φ) := by
  induction m generalizing U with
  | zero =>
    refine ⟨?_, by simp [control], ?_⟩
    · intro g hg
      obtain rfl := List.mem_singleton.mp hg
      exact hU
    · intro x φ
      simp only [control, reflectionCompile, List.map_cons, List.map_nil, run_gate, run_nil,
        reflectionGateMatrix]
      simpa [noWorkPrefixAnd] using! multiWireState_single t x U φ
  | succ j ih =>
    rw [control]
    split
    · subst j
      have hn := hct 0 (by decide)
      refine ⟨single_legal hn hU, ?_, ?_⟩
      · rw [single_length]
        decide
      · intro x φ
        simpa [noWorkPrefixAnd, List.range_succ] using! single_action hn hU x φ
    let V := (Qubit.root U).value
    let vs := (single (c j) t V).value
    let xs := toggle c t (c j) j
    let rs := (control c t j V).value
    obtain ⟨hV,hsq⟩ := Qubit.root_spec hU
    have hlast := hct j (by omega)
    have hv : reflectionLegal vs := single_legal hlast hV
    have hp : Set.InjOn c (Set.Iio j) := hc.mono (Set.Iio_subset_Iio (by omega))
    have ht : ∀ i < j, c i ≠ t := fun i hi => hct i (by omega)
    have hj : ∀ i < j, c i ≠ c j := by
      intro i hi he
      exact hi.ne (hc (show i < j+1 by omega) (show j < j+1 by omega) he)
    obtain ⟨hx,hxl,hxa⟩ := toggle_spec hp ht hj hlast.symm
    obtain ⟨hr,hrl,hra⟩ := ih hp ht hV
    change reflectionLegal (vs ++ xs ++ reflectionAdjoint vs ++ xs ++ rs) ∧ _ ∧ _
    refine ⟨?_,?_,?_⟩
    · simp only [reflectionLegal_append]
      exact ⟨⟨⟨⟨hv,hx⟩,reflectionAdjoint_legal _ hv⟩,hx⟩,hr⟩
    · change (vs ++ xs ++ reflectionAdjoint vs ++ xs ++ rs).length ≤ _
      change xs.length ≤ _ at hxl
      change rs.length ≤ _ at hrl
      simp only [List.length_append, reflectionAdjoint_length, show vs.length = 6 from rfl]
      nlinarith
    intro x φ
    let a := noWorkPrefixAnd (fun i => x (c i)) j
    let y := Function.update x (c j) (x (c j) ^^ a)
    have ha : noWorkPrefixAnd (fun i => y (c i)) j = a := prefix_update hj x _
    have hy : y (c j) = (x (c j) ^^ a) := Function.update_self _ _ _
    have he : Function.update y (c j)
        (y (c j) ^^ noWorkPrefixAnd (fun i => y (c i)) j) = x := by
      rw [ha,hy]
      simp [y]
    change Run 1 (reflectionCompile (vs ++ xs ++ reflectionAdjoint vs ++ xs ++ rs))
      (multiWireState t x φ) = _
    simp only [reflectionCompile_append, run_append]
    have htoggle := noWork_and_table_wireState c j (c j) t hlast ht xs hxa
    have hV' : V ∈ unitaryGroup Bool ℂ := hV
    rw [single_action hlast hV', htoggle, single_adjoint_action hlast hV']
    change Run 1 (reflectionCompile rs)
      (Run 1 (reflectionCompile xs)
        (multiWireState t y (ApplyGate (if y (c j) then Vᴴ else 1)
          (ApplyGate (if x (c j) then V else 1) φ)))) = _
    rw [htoggle, he, hra, hy, noWorkPrefixAnd_succ]
    change multiWireState t x (ApplyGate (if a then V else 1)
      (ApplyGate (if x (c j) ^^ a then Vᴴ else 1)
        (ApplyGate (if x (c j) then V else 1) φ))) =
      multiWireState t x (ApplyGate (if (a && x (c j)) then U else 1) φ)
    cases a <;> cases x (c j) <;> simp [applyGate_one]
    · rw [← applyGate_mul, show Vᴴ * V = 1 from hV.1, applyGate_one]
    · rw [← applyGate_mul, show V * Vᴴ = 1 from hV.2, applyGate_one]
    · rw [← applyGate_mul, show V * V = U from hsq]

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
