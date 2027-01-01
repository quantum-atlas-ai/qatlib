/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.ZeroPlacement

/-!
# Dense wire assignments for both control reductions

The n = m + 2 data sites always come first. The fresh circuit needs
m + 1 zero bits including the phase target. The circuit with conditionally
clean controls uses two zero bits, independently of m.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.ZeroWires

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli FinalControl ControlAction ReferencedBranches

variable {N : ℕ}
open ZeroPlacement

variable {m : ℕ}

/-- First data wire. -/
def first (m s : ℕ) : Fin (m+2+s) := (0 : Fin (m+2)).castAdd s

/-- Second data wire. -/
def second (m s : ℕ) : Fin (m+2+s) := (1 : Fin (m+2)).castAdd s

/-- Every further input in increasing address order. -/
def remaining (m s : ℕ) : List (Fin (m+2+s)) :=
  List.ofFn fun i : Fin m => i.succ.succ.castAdd s

/-- The data inputs in both constructions are precisely the original register. -/
theorem all_sites (m s : ℕ) : first m s :: second m s :: remaining m s = sites (m+2) s := by
  rw [sites, List.ofFn_succ, List.ofFn_succ]
  rfl

/-- Pair one fresh work bit with each new input. -/
def pairs (m : ℕ) : FreshControls.Tail (m+2+(m+1)) :=
  List.ofFn fun i : Fin m => (i.succ.succ.castAdd (m+1), Fin.natAdd (m+2) i.castSucc)

/-- Final clean phase bit in the fresh-flag register. -/
def target (m : ℕ) : Fin (m+2+(m+1)) := Fin.natAdd (m+2) (Fin.last m)

/-- Each of the m extra inputs receives its own fresh flag. -/
theorem pairs_length (m : ℕ) : (pairs m).length = m := List.length_ofFn

/-- The first components of the pairs complete the logical input list. -/
theorem fresh_sites (m : ℕ) :
    FreshControls.inputs (first m (m+1)) (second m (m+1)) (pairs m) = sites (m+2) (m+1) := by
  rw [FreshControls.inputs, pairs, List.map_ofFn]
  exact all_sites m (m+1)

/-- No auxiliary site can alias a logical input. -/
theorem outside {n s : ℕ} (i : Fin s) : Fin.natAdd n i ∉ sites n s := by
  intro h
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp h
  have hv := congrArg Fin.val hj
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- The fresh register layout is valid without any extra sites. -/
theorem fresh_distinct (m : ℕ) :
    FreshControls.Distinct (first m (m+1)) (second m (m+1)) (target m) (pairs m) := by
  apply (ZeroControls.fresh_perm _ _ _ _).symm.nodup
  rw [fresh_sites, pairs, List.map_ofFn, List.nodup_append']
  refine ⟨List.nodup_ofFn.mpr (Fin.castAdd_injective _ _), List.nodup_cons.mpr ⟨?_,?_⟩,?_⟩
  · intro h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    have hv := congrArg Fin.val ((Fin.natAdd_injective _ _) hi)
    change i.val = m at hv
    omega
  · exact List.nodup_ofFn.mpr ((Fin.natAdd_injective _ _).comp (Fin.castSucc_injective m))
  · intro i hi h
    rcases List.mem_cons.mp h with rfl | h
    · exact outside _ hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact outside _ hi

/-- Clean embedding supplies all m temporary flags and the final flag. -/
theorem fresh_clean (x : Reg (m+2)) :
    FreshControls.Clean (pairs m) (place (m+1) x) ∧ place (m+1) x (target m) = false := by
  refine ⟨?_,Fin.append_right _ _ (Fin.last m)⟩
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  exact Fin.append_right _ _ i.castSucc

/-- The two true ancillae in the borrowed construction, in order. -/
def flag (m : ℕ) (i : Fin 2) : Fin (m+2+2) := Fin.natAdd (m+2) i

/-- All m + 2 original data sites and both true clean sites are distinct. -/
theorem borrowed_distinct (m : ℕ) :
    ConditionalControls.Distinct (first m 2) (second m 2) (flag m 0) (flag m 1)
      (remaining m 2) := by
  rw [ConditionalControls.Distinct, all_sites, List.nodup_cons, List.nodup_cons,
    List.mem_cons, not_or]
  refine ⟨⟨fun h => ?_, outside _⟩, outside _, List.nodup_ofFn.mpr (Fin.castAdd_injective _ _)⟩
  exact (by decide : (0 : Fin 2) ≠ 1) ((Fin.natAdd_injective _ _) h)

/-- With at least three inputs there is a further data wire for the final pair. -/
theorem borrowed_nonempty (hm : 0 < m) : remaining m 2 ≠ [] := by
  intro h
  have hs := congrArg List.length h
  simp only [remaining, List.length_ofFn, List.length_nil] at hs
  omega

end Qatlib.Papers.ImagDBrak24.MainResults.ZeroWires
