/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibTests.CosetAlgebra
public import Qatlib.Papers.GroupIsom10.MainResults.SigmaDiag
public import Qatlib.Papers.GroupIsom10.MainResults.Model

@[expose] public section


/-! # Satisfiable source models and a defective legacy success interface

The concrete group is nontrivial and belongs to class S. The legacy declared
success/time fields permit an always-none output while all old conditional
correctness obligations hold. This is a model diagnostic, never an algorithm
or a proof of paper Theorem 3.1.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Qatlib.Papers.GroupIsom10.MainResults.Model
open Qatlib.Papers.GroupIsom10.MainResults.StandardDecomposition
open QatlibTests.CosetAlgebra

namespace QatlibTests.GroupSourceModels

/-- The nontrivial concrete input group has an actual coprime abelian-cyclic decomposition. -/
theorem actualInput : InClassS (Multiplicative (ZMod 2)) := by
  refine ⟨⊤, 1, 1, ?_⟩
  exact {
    m_pos := by decide
    normal := inferInstance
    comm := fun a _ b _ => mul_comm a b
    coprime := by simp
    order_y := by simp
    sup_eq_top := by simp }

/-- Its nonidentity element has prime order, so prime-power hypotheses can be satisfied. -/
theorem actualOrder : orderOf e1 = 2 := by
  rw [e1, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

/-- The literal Sigma conditions admit a genuinely nonempty family in the actual model. -/
theorem actualSigma : IsSigma ({e1} : Set (Multiplicative (ZMod 2))) := by
  constructor
  · intro s hs
    have he : s = e1 := Set.mem_singleton_iff.mp hs
    subst s
    exact ⟨2, 1, by decide, by decide, by simp [actualOrder]⟩
  · intro s _
    simp [commutator_eq_bot]
  · intro s _ g _
    exact mul_comm s g

/-- An always-failing old interface passes its declared budget, success and conditional output checks. -/
theorem legacyMayFail :
    ∃ alg : QuantumAlgorithm Unit
        (Option (Finset (Multiplicative (ZMod 2)) × Multiplicative (ZMod 2))),
      PolyBounded (fun _ => Nat.log2 (Nat.card (Multiplicative (ZMod 2)) + 1)) alg ∧
      HighProbability alg ∧
      (∀ U ν, alg.run () = some (U, ν) →
        InD (Subgroup.closure (U : Set (Multiplicative (ZMod 2)))) ν (orderOf ν)) ∧
      alg.run () = none := by
  let alg : QuantumAlgorithm Unit
      (Option (Finset (Multiplicative (ZMod 2)) × Multiplicative (ZMod 2))) := {
    time := fun _ => 0
    run := fun _ => none
    succ := fun _ => 1 }
  refine ⟨alg, ?_, ?_, ?_, rfl⟩
  · exact ⟨0, 0, fun _ => by simp [alg]⟩
  · intro x
    norm_num [alg]
  · intro U ν h
    simp [alg] at h

end QatlibTests.GroupSourceModels
