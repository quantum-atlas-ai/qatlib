/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Address
public import Qatlib.Papers.QImagTime19.MainResults.Resource.Synthesis
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Numerical compilation of one two-level instruction

Route the two addresses, apply the selected controlled qubit and
reverse the routing. Routing only uses fixed X and CNOTs, so it
contributes gates but no new real parameters. A phase uses the same
algorithm on the address and its neighbour in the last bit.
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

variable {m : ℕ} {x y : Reg (m+1)} {U : Matrix Bool Bool ℂ}
open Synthesis

/-- Gates per instruction at width `q > 0`, including routing and
its inverse. -/
def perInstruction (q : ℕ) : ℕ := 256*q^2 + 4*q + 6

/-- Compile a block on two addresses. The route and its adjoint are
static address permutations. -/
def pair (x y : Reg (m+1)) (U : Matrix Bool Bool ℂ) :
    DenseElimination.Run (List (ReflectionGate (m+1))) :=
  (canonical m U).bind fun gs =>
    let p := route x y
    ⟨p ++ gs ++ reflectionAdjoint p, 0⟩

/-- Both running time bounds refer to the computed list and its
numerical parameters. -/
theorem pair_spec (hxy : x ≠ y) (hU : U ∈ unitaryGroup Bool ℂ) :
    let r := pair x y U
    Implements (twoLevelMatrix (.pair x y U)) r.value ∧
      r.value.length ≤ perInstruction (m+1) ∧ r.work ≤ 529*m := by
  obtain ⟨hr,hn,hx,hy⟩ := route_spec hxy
  obtain ⟨hl,hb,he⟩ := canonical_spec m hU
  have hp : knownControlAddress m false ≠ knownControlAddress m true := by
    intro h
    have hu := congrFun h (Fin.last m)
    simp [knownControlAddress] at hu
  dsimp only [pair, DenseElimination.Run.bind]
  refine ⟨⟨?_,?_⟩,?_,canonical_work _ _⟩
  · rw [reflectionLegal_append, reflectionLegal_append]
    exact ⟨⟨hr,hl⟩,reflectionAdjoint_legal _ hr⟩
  · apply matrix_of_run
    intro ψ
    rw [run_reflectionCompile, reflectionProgramMatrix_append, reflectionProgramMatrix_append,
      reflectionAdjoint_matrix _ hr, he, ApplyGate, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [run_reflectionCompile, ApplyGate] at hx hy
    exact known_two_level_unitary_conjugate _ (reflectionProgramMatrix_unitary _ hr) x y _ _
      hxy hp hx hy U ψ
  · rw [List.length_append,List.length_append,reflectionAdjoint_length,perInstruction]
    linarith

/-- A diagonal gate with the phase at the first address. -/
def phaseBlock (z : ℂ) : Matrix Bool Bool ℂ := diagonal fun i => if i then 1 else z

private theorem phaseBlock_eq (x y : Reg (m+1)) (z : ℂ) :
    twoLevelMatrix (.pair x y (phaseBlock z)) = twoLevelMatrix (.phase x z) := by
  ext i j
  by_cases hi : i = x
  · subst i
    simp [twoLevelMatrix,phaseBlock,eq_comm]
  by_cases hj : i = y
  · subst i
    by_cases h : j = x
    · subst j
      simp [twoLevelMatrix,phaseBlock,hi]
    · simp [twoLevelMatrix,phaseBlock,hi,h,eq_comm]
  · simp [twoLevelMatrix,hi,hj]

/-- Compile a rotation or phase in a nonempty register. -/
def instruction : TwoLevelInstruction (Reg (m+1)) →
    DenseElimination.Run (List (ReflectionGate (m+1)))
  | .pair x y U => pair x y U
  | .phase x z => pair x (Function.update x (Fin.last m) (!(x (Fin.last m)))) (phaseBlock z)

/-- Query-free exact implementation of the specified instruction,
including one-address phase corrections. -/
theorem instruction_spec (g : TwoLevelInstruction (Reg (m+1))) (hg : twoLevelLegal g) :
    let r := instruction g
    Implements (twoLevelMatrix g) r.value ∧
      r.value.length ≤ perInstruction (m+1) ∧ r.work ≤ 529*m := by
  cases g with
  | pair x y U => exact pair_spec hg.1 hg.2
  | phase x z =>
    let y := Function.update x (Fin.last m) (!(x (Fin.last m)))
    have hxy : x ≠ y := by
      intro h
      have he := congrFun h (Fin.last m)
      simp [y] at he
    have hz : phaseBlock z ∈ unitaryGroup Bool ℂ := by
      change (starRingEnd ℂ) z * z = 1 at hg
      rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
      ext a b
      cases a <;> cases b <;> simp [phaseBlock,Matrix.mul_apply,hg]
    rw [← phaseBlock_eq x y]
    exact pair_spec hxy hz

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
