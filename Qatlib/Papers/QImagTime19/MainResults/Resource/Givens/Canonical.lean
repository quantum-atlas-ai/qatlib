/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Control

@[expose] public section

/-!
# The controlled table on the canonical address pair

The final bit holds the target. All preceding bits must be true.
Using `knownCanonicalPair_action` identifies the computed gate list
with a two-level matrix on the full space, including superpositions.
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

/-- The prefix wires of an `m+1` register, targeting the final bit. -/
def canonical (m : ℕ) (U : Matrix Bool Bool ℂ) :
    DenseElimination.Run (List (ReflectionGate (m+1))) :=
  control (noWorkControlWires m 0) (Fin.last m) m U

theorem canonical_work (m : ℕ) (U : Matrix Bool Bool ℂ) :
    (canonical m U).work ≤ 529*m := control_work _ _ _ _

private theorem prefix_controls (x : Reg m) (b : Bool) :
    noWorkPrefixAnd (fun i => knownDataEquiv m (x,b) (noWorkControlWires m 0 i)) m =
      allControlTrue m x := by
  have he (i : ℕ) (hi : i < m) :
      knownDataEquiv m (x,b) (noWorkControlWires m 0 i) = x ⟨i,hi⟩ := by
    simp only [noWorkControlWires, dite_eq_left hi]
    exact knownDataEquiv_control m x b ⟨i,hi⟩
  rw [allControlTrue_eq_decide, Bool.eq_iff_iff]
  simp only [noWorkPrefixAnd,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h i
    exact (he i i.isLt).symm.trans (h i i.isLt)
  · intro h i hi
    rw [he i hi]
    exact h _

private theorem canonical_column (x : Reg m) (b : Bool)
    (gs : List (ReflectionGate (m+1)))
    (hg : ∀ (y : Reg (m+1)) (φ : QState Bool),
      Run 1 (reflectionCompile gs) (multiWireState (Fin.last m) y φ) =
        multiWireState (Fin.last m) y (ApplyGate
          (if noWorkPrefixAnd (fun i => y (noWorkControlWires m 0 i)) m then U else 1) φ)) :
    ApplyGate (reflectionProgramMatrix gs) (Ket (knownDataEquiv m (x,b))) =
      ApplyGate (twoLevelMatrix (.pair (knownControlAddress m false)
        (knownControlAddress m true) U)) (Ket (knownDataEquiv m (x,b))) := by
  have hk := multiWireState_ket (Fin.last m) (knownDataEquiv m (x,b))
  rw [knownDataEquiv_target] at hk
  have hs := noWorkControlJoin_wireState m x b
  rw [noWorkControlSplit_symm_data] at hs
  have hh : relabelState (knownDataEquiv m) (Ket (x,b)) = Ket (knownDataEquiv m (x,b)) := by
    funext i
    simp [relabelState, ket_apply, Equiv.symm_apply_eq]
  have h := knownCanonicalPair_action m U (Ket (x,b))
  change relabelState _ (ApplyGate _ _) = ApplyGate _ _ at h
  rw [hh, multiKnownGate_ket] at h
  rw [← h, ← run_reflectionCompile, ← hk, hg, prefix_controls, hs]
  funext i
  simp only [applyGate_eq_mulVec_ket]
  simp [relabelState, ket_apply, Equiv.symm_apply_eq]

/-- The exact matrix of the no-ancilla table, with its gate count. -/
theorem canonical_spec (m : ℕ) (hU : U ∈ unitaryGroup Bool ℂ) :
    let gs := (canonical m U).value
    reflectionLegal gs ∧ gs.length ≤ 256*(m+1)^2 ∧
    reflectionProgramMatrix gs =
      twoLevelMatrix (.pair (knownControlAddress m false) (knownControlAddress m true) U) := by
  have hc : Set.InjOn (noWorkControlWires m 0) (Set.Iio m) := by
    intro i hi j hj he
    change i < m at hi
    change j < m at hj
    simpa only [noWorkControlWires,dite_eq_left hi,dite_eq_left hj] using! congrArg Fin.val he
  have ht (i : ℕ) (hi : i < m) : noWorkControlWires m 0 i ≠ Fin.last m := by
    intro h
    have hh := congrArg Fin.val h
    simp only [noWorkControlWires, dite_eq_left hi, Fin.val_last] at hh
    exact hi.ne hh
  obtain ⟨hl,hn,ha⟩ := control_spec hc ht hU
  refine ⟨hl,hn,?_⟩
  ext i j
  obtain ⟨⟨x,b⟩,rfl⟩ := (knownDataEquiv m).surjective j
  simpa only [applyGate_eq_mulVec_ket] using! congrFun (canonical_column x b _ ha) i

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
