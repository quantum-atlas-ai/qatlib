/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.MeasuredErase

/-!
# Native T costs on signed measurement records

Appendix V A of [GluzaEtAl2024ImagDBrak] compares uncomputation
strategies. A trace keeps the original native instruction list, explicit
computational-basis measurement outcomes and the separate arbitrary
phase pulse. The matrix of a branch is unnormalized. Counts include
both T and T†, without assigning an angle-independent synthesis cost
to a variable phase.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.PhaseTrace

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase

variable {N : ℕ}

/-- One elementary operation along a measurement record. -/
inductive Event (N : ℕ) where
  | native (g : Instruction N)
  | phase (wire : Fin N) (angle : ℝ)
  | read (wire : Fin N) (outcome : Bool)

/-- Chronological trace for the fixed branch, including each readout. -/
abbrev Trace (N : ℕ) := List (Event N)

/-- Embed a Clifford and T list in the larger alphabet. -/
def emit (gs : List (Instruction N)) : Trace N := gs.map Event.native

/-- The matrix of one event, with the selected projector at each measurement. -/
def operator : Event N → Matrix (Reg N) (Reg N) ℂ
  | .native g => reflectionProgramMatrix g.lower
  | .phase i θ => wireGate N i (Rz θ)
  | .read i b => wireGate N i (Matrix.single b b 1)

/-- Ordered product acting on a state, with the first instruction acting first. -/
def effect : Trace N → Matrix (Reg N) (Reg N) ℂ
  | [] => 1
  | g :: gs => effect gs * operator g

/-- Retain every native gate, including all conditional gates selected by the record. -/
def gates (xs : Trace N) : List (Instruction N) :=
  xs.filterMap fun x => match x with
    | .native g => some g
    | _ => none

/-- Arbitrary single-site phases, including their actual angles. -/
def phases (xs : Trace N) : List (Fin N × ℝ) :=
  xs.filterMap fun x => match x with
    | .phase i θ => some (i,θ)
    | _ => none

/-- Computational readouts in execution order. -/
def records (xs : Trace N) : List (Fin N × Bool) :=
  xs.filterMap fun x => match x with
    | .read i b => some (i,b)
    | _ => none

/-- Legality of the native gates and the actual T, CZ, measurement and
variable-phase counts, all read from the same trace. -/
def Costs (xs : Trace N) (t z m p : ℕ) : Prop :=
  reflectionLegal (lower (gates xs)) ∧ tCount (gates xs) = t ∧ czCount (gates xs) = z ∧
    (records xs).length = m ∧ (phases xs).length = p

/-- Sequential programs compose in reverse matrix order. -/
theorem effect_append (xs ys : Trace N) :
    effect (xs ++ ys) = effect ys * effect xs := by
  induction xs with
  | nil => simp [effect]
  | cons x xs ih => rw [List.cons_append, effect, effect, ih, Matrix.mul_assoc]

/-- Embedding the native gate alphabet preserves the actual circuit operator. -/
theorem effect_emit (gs : List (Instruction N)) :
    effect (emit gs) = reflectionProgramMatrix (lower gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change effect (emit gs) * reflectionProgramMatrix g.lower =
      reflectionProgramMatrix (g.lower ++ lower gs)
    rw [reflectionProgramMatrix_append, ih]

/-- Each part of the count is additive when two traces are concatenated. -/
theorem Costs.append {xs ys : Trace N} {a b c d i j k l : ℕ}
    (hx : Costs xs a b c d) (hy : Costs ys i j k l) :
    Costs (xs ++ ys) (a+i) (b+j) (c+k) (d+l) := by
  have hg : gates (xs ++ ys) = gates xs ++ gates ys := List.filterMap_append
  have hm : records (xs ++ ys) = records xs ++ records ys := List.filterMap_append
  have hp : phases (xs ++ ys) = phases xs ++ phases ys := List.filterMap_append
  have hl (u v : List (Instruction N)) : lower (u ++ v) = lower u ++ lower v := by simp [lower]
  unfold Costs tCount czCount at hx hy ⊢
  rcases hx with ⟨hx,ha,hb,hc,hd⟩
  rcases hy with ⟨hy,hi,hj,hk,hl'⟩
  simp only [hg, hm, hp, hl, reflectionLegal_append, List.filter_append, List.length_append,
    hx, hy, ha, hb, hc, hd, hi, hj, hk, hl', and_self]

/-- The empty trace uses no gates or readouts. -/
theorem empty_cost : Costs ([] : Trace N) 0 0 0 0 :=
  ⟨by simp [gates, lower, reflectionLegal],rfl,rfl,rfl,rfl⟩

/-- A native gate word needs no measurements or unsynthesized angles. -/
theorem native_cost (gs : List (Instruction N)) (h : reflectionLegal (lower gs)) :
    Costs (emit gs) (tCount gs) (czCount gs) 0 0 := by
  have he : gates (emit gs) = gs ∧ records (emit gs) = [] ∧ phases (emit gs) = [] := by
    clear h
    induction gs with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons g gs ih => exact ⟨congrArg (g :: ·) ih.1,ih.2⟩
  rw [Costs, he.1, he.2.1, he.2.2]
  exact ⟨h,rfl,rfl,rfl,rfl⟩

/-- An arbitrary-angle instruction is one phase and is not a named T gate. -/
theorem phase_cost (i : Fin N) (θ : ℝ) : Costs [.phase i θ] 0 0 0 1 :=
  ⟨by simp [gates, lower, reflectionLegal],rfl,rfl,rfl,rfl⟩

/-- A single X gate is Clifford. -/
theorem flip_cost (i : Fin N) : Costs (emit [.x i]) 0 0 0 0 :=
  native_cost _ (by simp [lower, Instruction.lower, reflectionLegal, reflectionGateLegal,
    pauliX_unitary])

/-- The native realization of a single AND or its coherent inverse. -/
def relative (a b u : Fin N) : Trace N := emit (margolus a b u)

/-- The relative Toffoli word uses three CZ and four T instructions. -/
theorem relative_cost {a b u : Fin N} (ha : a ≠ u) (hb : b ≠ u) :
    Costs (relative a b u) 4 3 0 0 := by
  have h := native_cost _ (margolus_legal a b u ha hb)
  rw [(margolus_counts _ _ _).1, (margolus_counts _ _ _).2] at h
  exact h

/-- The same native word performs the forward computation and its adjoint. -/
theorem relative_matrix (a b u : Fin N) :
    effect (relative a b u) = reflectionProgramMatrix (sourceRelativeToffoliSteps a b u) := by
  rw [relative, effect_emit, margolus_matrix, sourceRelativeToffoliSteps_adjoint]

/-- Insert a projector between the native H and the selected recovery gates. -/
def erase (a b u : Fin N) (m : Bool) : Trace N :=
  emit [.h u] ++ [.read u m] ++ emit (postReadout a b u m)

/-- No T instruction occurs on either branch of a measured erasure. -/
theorem erase_cost {a b : Fin N} (hab : a ≠ b) (u : Fin N) (m : Bool) :
    Costs (erase a b u m) 0 (if m then 1 else 0) 1 0 := by
  have hg : gates (erase a b u m) = measuredGates a b u m := by cases m <;> rfl
  rw [Costs, hg]
  exact ⟨measured_legal _ _ _ hab _, (measured_counts _ _ _ _).2, (measured_counts _ _ _ _).1,
    by cases m <;> rfl, by cases m <;> rfl⟩

/-- The counted trace has the unnormalized recovery operator of the measured ladder. -/
theorem erase_matrix (a b u : Fin N) (m : Bool) :
    effect (erase a b u m) = recover a b u m := by
  rw [erase, effect_append, effect_append, effect_emit, effect_emit, effect, effect,
    operator, Matrix.one_mul, ← Matrix.mul_assoc, measured_matrix]

end Qatlib.Papers.ImagDBrak24.MainResults.PhaseTrace
