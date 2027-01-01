/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.PhaseTrace

/-!
# The unpaired Toffoli in a controlled operation

The middle gate `W` of Eq. (209) in [GluzaEtAl2024ImagDBrak] has a
target which need not be fresh for MCX. Here its complete instruction
list realizes a Toffoli without a relative phase. We retain precisely
the same seven-T implementation when this gate writes a clean flag for
the phase operation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.ExactToffoli

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace

variable {N : ℕ}

/-- The standard fifteen-operation Toffoli, expanding each CNOT into
one CZ and its two local basis changes. -/
def full (a b t : Fin N) : List (Instruction N) :=
  [.h t] ++ cnotWord b t ++ [.t t true] ++ cnotWord a t ++
    [.t t false] ++ cnotWord b t ++ [.t t true] ++ cnotWord a t ++
    [.t b false, .t t false, .h t] ++ cnotWord a b ++
    [.t a false, .t b true] ++ cnotWord a b

private theorem adj_t : tGateᴴ = tGateAdj := by
  ext i j
  cases i <;> cases j <;>
    simp [tGate, tGateAdj, Rz, Matrix.conjTranspose_apply, RCLike.star_def,
      ← Complex.exp_conj, map_ofNat]

private theorem full_legal {a b t : Fin N} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    reflectionLegal (lower (full a b t)) := by
  simp [full, cnotWord, Instruction.lower, lower, feedback, reflectionLegal,
    reflectionGateLegal, hadamard_unitary, adj_t, tGate_mem_unitary,
    tGateAdj_mem_unitary, hab, hat, hbt]

/-- Seven T or inverse T gates and six CZs, read from the native list. -/
theorem full_cost {a b t : Fin N} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    Costs (emit (full a b t)) 7 6 0 0 :=
  native_cost _ (full_legal hab hat hbt)

private theorem cx_action (a t : Fin N) :
    reflectionProgramMatrix (lower (cnotWord a t)) = cnotGate N a t := by
  have hh : wireGate N t Hadamard * wireGate N t Hadamard = 1 := by
    rw [wireGate_mul, hadamard_mul_self, wireGate_one]
  simp only [cnotWord, lower, List.flatMap_cons, List.flatMap_nil, Instruction.lower, feedback,
    List.cons_append, List.nil_append, ↓reduceIte, reflectionProgramMatrix,
    reflectionGateMatrix, Matrix.one_mul, hh, Matrix.mul_assoc, Matrix.mul_one]

/-- Exact matrix identity with the library's standard Toffoli program. -/
theorem full_matrix (a b t : Fin N) :
    effect (emit (full a b t)) = reflectionProgramMatrix (toffoliLocalSteps a b t) := by
  have h (gs hs : List (Instruction N)) : lower (gs ++ hs) = lower gs ++ lower hs := by
    simp [lower]
  simp only [effect_emit, full, h, reflectionProgramMatrix_append, cx_action]
  simp only [lower, List.flatMap_cons, List.flatMap_nil, Instruction.lower,
    List.cons_append, List.nil_append, Bool.false_eq_true, ↓reduceIte, adj_t,
    toffoliLocalSteps, reflectionProgramMatrix, reflectionGateMatrix, Matrix.one_mul,
    Matrix.mul_assoc]

/-- The last target can start in either computational value. -/
theorem full_basis {a b t : Fin N} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : Reg N) :
    ApplyGate (effect (emit (full a b t))) (Ket x) =
      Ket (Function.update x t (x t ^^ (x a && x b))) := by
  rw [full_matrix, ← run_reflectionCompile]
  exact (local_toffoli_fifteen_exact _ _ _ _ hab hat hbt).2.2 x

/-- The relative version is cheaper but can carry a sign on a borrowed target. -/
theorem relative_basis {a b u : Fin N} (ha : a ≠ u) (hb : b ≠ u) (x : Reg N) :
    ApplyGate (effect (relative a b u)) (Ket x) =
      (if x a && !x b && x u then (-1:ℂ) else 1) •
        Ket (Function.update x u (x u ^^ (x a && x b))) := by
  rw [relative_matrix, ← run_reflectionCompile]
  exact sourceRelativeToffoliSteps_ket _ _ _ ha hb x

/-- On a fresh flag the relative sign and the preexisting target bit disappear. -/
theorem write_clean {a b u : Fin N} (ha : a ≠ u) (hb : b ≠ u) (x : Reg N) (h : x u = false) :
    ApplyGate (effect (relative a b u)) (Ket x) = Ket (Function.update x u (x a && x b)) := by
  rw [relative_basis ha hb x]
  simp [h]

/-- Measurement acts on the computed bit, regardless of whether the bit
was written by the relative or the full Toffoli. -/
theorem erase_written {a b u : Fin N} (hab : a ≠ b) (ha : a ≠ u) (hb : b ≠ u) (m : Bool)
    (x : Reg N) (h : x u = false) :
    ApplyGate (effect (erase a b u m)) (Ket (Function.update x u (x a && x b))) =
      (Real.sqrt 2 : ℂ)⁻¹ • Ket x := by
  rw [← write_clean ha hb x h, relative_matrix, ← run_reflectionCompile, erase_matrix]
  exact recover_clean _ _ _ hab ha hb m x h

/-- A native X toggles one bit, with no sign. -/
theorem flip_basis (i : Fin N) (x : Reg N) :
    ApplyGate (effect (emit [.x i])) (Ket x) = Ket (Function.update x i (!x i)) := by
  rw [effect_emit]
  change ApplyGate (1 * wireGate N i PauliX) _ = _
  rw [Matrix.one_mul, applyGate_wireGate_ket]
  cases x i <;> simp [PauliX, permMatrix]

end Qatlib.Papers.ImagDBrak24.MainResults.ExactToffoli
