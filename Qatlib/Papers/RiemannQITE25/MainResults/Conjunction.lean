/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.CountToffoliGadget
public import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.ReflectionCompile.CleanZeroReflection

@[expose] public section

/-!
# A clean conjunction ladder using three CNOTs per flag

This implements the predicate used in the reference-state phase of
arXiv:2504.01065v1, Section 3.1. Each fresh target is zero when first
written, so the sign in the relative Toffoli action is always positive.
The inverse later acts on the whole image of this computation. The proof
does not assume a relative Toffoli agrees with a Toffoli on arbitrary data.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.Conjunction

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl

/-- The number of two-wire CNOTs in a local word of unary gates and CNOTs. -/
def cnots {N : ℕ} (gs : List (ReflectionGate N)) : ℕ :=
  (gs.filter Sum.isRight).length

/-- Counting CNOTs is additive under sequential composition. -/
@[simp] theorem cnots_append {N : ℕ} (gs hs : List (ReflectionGate N)) :
    cnots (gs ++ hs) = cnots gs + cnots hs := by
  simp [cnots]

/-- Taking the adjoint preserves the CNOT count. -/
@[simp] theorem cnots_adjoint {N : ℕ} (gs : List (ReflectionGate N)) :
    cnots (reflectionAdjoint gs) = cnots gs := by
  have h (g : ReflectionGate N) : (reflectionGateAdjoint g).isRight = g.isRight := by
    cases g <;> rfl
  simp [cnots, reflectionAdjoint, List.filter_map, Function.comp_def, h]

/-- The relative sign vanishes on a fresh target, so both implementations
write precisely the same computational basis vector on that subspace. -/
theorem fresh_target {N : ℕ} (a b t : Fin N) (hab : a ≠ b) (hat : a ≠ t)
    (hbt : b ≠ t) (x : Reg N) (hx : x t = false) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (reflectionCompile (sourceRelativeToffoliSteps a b t))
        (Ket x) =
      Run 1 (reflectionCompile (toffoliLocalSteps a b t)) (Ket x) := by
  rw [sourceRelativeToffoliSteps_ket a b t hat hbt,
    (local_toffoli_fifteen_exact N a b t hab hat hbt).2.2]
  simp [hx]

/-- Write flag `i` from the first two data bits or from the preceding flag
and the next data bit. -/
def andRung (n : ℕ) (i : Fin (n - 1)) : List (ReflectionGate (n + (n - 1))) :=
  if h : i.val = 0 then
    sourceRelativeToffoliSteps (reflectionDataWire n ⟨0, by omega⟩)
      (reflectionDataWire n ⟨1, by omega⟩) (reflectionWorkWire n i)
  else
    sourceRelativeToffoliSteps (reflectionDataWire n ⟨i.val + 1, by omega⟩)
      (reflectionWorkWire n ⟨i.val - 1, by omega⟩) (reflectionWorkWire n i)

/-- Compute the first `m` flags on a register of `n` inputs and `n-1` work bits. -/
def ladder (n : ℕ) : ℕ → List (ReflectionGate (n + (n - 1)))
  | 0 => []
  | m + 1 => ladder n m ++ if h : m < n - 1 then andRung n ⟨m,h⟩ else []

private theorem work_ne_data (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    reflectionDataWire n j ≠ reflectionWorkWire n i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [reflectionDataWire, reflectionWorkWire, Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem work_ne_prev (n : ℕ) (i : Fin (n - 1)) (hi : i.val ≠ 0) :
    reflectionWorkWire n ⟨i.val - 1, by omega⟩ ≠ reflectionWorkWire n i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [reflectionWorkWire, Fin.val_natAdd] at hv
  omega

/-- All controls are distinct from their target and every one-qubit gate is unitary. -/
theorem ladder_legal (n m : ℕ) : reflectionLegal (ladder n m) := by
  induction m with
  | zero => simp [ladder, reflectionLegal]
  | succ m ih =>
    rw [ladder, reflectionLegal_append]
    refine ⟨ih, ?_⟩
    split
    · unfold andRung
      split
      · exact sourceRelativeToffoliSteps_legal _ _ _ (work_ne_data _ _ _) (work_ne_data _ _ _)
      · rename_i hi
        exact sourceRelativeToffoliSteps_legal _ _ _ (work_ne_data _ _ _) (work_ne_prev _ _ hi)
    · simp [reflectionLegal]

/-- Each step contributes three CNOTs and four one-qubit rotations. -/
theorem ladder_cost (n m : ℕ) (hm : m ≤ n - 1) :
    cnots (ladder n m) = 3 * m ∧ (ladder n m).length = 7 * m := by
  have hr (i : Fin (n - 1)) : cnots (andRung n i) = 3 ∧ (andRung n i).length = 7 := by
    unfold andRung
    split <;> exact ⟨rfl, rfl⟩
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    have h : m < n - 1 := hm
    have hi := ih h.le
    rw [ladder, dite_eq_left h, cnots_append, List.length_append, (hr _).1, (hr _).2]
    omega

private theorem rung_agrees (n : ℕ) (i : Fin (n - 1)) (x : Reg n) :
    let v := localAndPrefixBasis n x i.val
    Run 1 (reflectionCompile (andRung n i)) (Ket v) =
      Run 1 (reflectionCompile (localAndStage n i)) (Ket v) := by
  intro v
  have hv : v (reflectionWorkWire n i) = false := by simp [v, localAndPrefixBasis]
  unfold andRung localAndStage
  split
  · apply fresh_target _ _ _ _ (work_ne_data _ _ _) (work_ne_data _ _ _) _ hv
    intro he
    have := congrArg Fin.val he
    simp [reflectionDataWire] at this
  · rename_i hi
    exact fresh_target _ _ _ (work_ne_data _ _ _) (work_ne_data _ _ _) (work_ne_prev _ _ hi) _ hv

/-- Starting with clean work bits, the computed prefix has the same semantics
as the full Toffoli implementation, with no relative phase on any address. -/
theorem ladder_action (n m : ℕ) (hm : m ≤ n - 1) (x : Reg n) :
    Run 1 (reflectionCompile (ladder n m))
      (Ket ((reflectionSplit n).symm (x, fun _ => false))) = Ket (localAndPrefixBasis n x m) := by
  induction m with
  | zero => simp [ladder, reflectionCompile, localAndPrefixBasis]
  | succ m ih =>
    have h : m < n - 1 := hm
    rw [ladder, dite_eq_left h, reflectionCompile_append, run_append, ih h.le, rung_agrees]
    have hx := localAndPrefix_action n (m + 1) hm x
    rw [localAndPrefix, dite_eq_left h, reflectionCompile_append, run_append,
      localAndPrefix_action n m h.le] at hx
    exact hx

/-- The literal adjoint returns the work register to zero on each computed address. -/
theorem ladder_uncompute (n m : ℕ) (hm : m ≤ n - 1) (x : Reg n) :
    Run 1 (reflectionCompile (reflectionAdjoint (ladder n m)))
      (Ket (localAndPrefixBasis n x m)) =
        Ket ((reflectionSplit n).symm (x, fun _ => false)) := by
  rw [← ladder_action n m hm x, run_reflectionCompile, run_reflectionCompile,
    reflectionAdjoint_matrix _ (ladder_legal n m), ApplyGate, ApplyGate, Matrix.mulVec_mulVec]
  have h := (Matrix.mem_unitaryGroup_iff').mp
    (reflectionProgramMatrix_unitary _ (ladder_legal n m))
  rw [Matrix.star_eq_conjTranspose] at h
  rw [h, Matrix.one_mulVec]

end Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
