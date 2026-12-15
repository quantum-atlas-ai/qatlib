/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates

@[expose] public section

/-!
# Three-wire parity phase

The `Z ⊗ Z ⊗ Z` parity circuit is the diagonal part of the
Pauli exponential examples in [SetiaWhitfield2018], §VI.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

namespace Qatlib.Papers.BKFermion17.GateWords

/-- The two diagonal eigenvalues of the rotation `exp(i θ Z)`. -/
noncomputable def centeredPhase (θ : ℝ) (b : Bool) : ℂ :=
  Complex.exp (((if b then -θ else θ : ℝ) : ℂ) * Complex.I)

/-- The five actual local instructions in the diagonal three-wire circuit. -/
noncomputable def parityPhaseWord (θ : ℝ) : List (ReflectionGate 3) :=
  [.inr (0,2), .inr (1,2), .inl (2, Matrix.diagonal (centeredPhase θ)),
   .inr (1,2), .inr (0,2)]

/-- There are four controlled-NOT instructions and one phase instruction in
the explicit parity circuit. -/
theorem parity_phase_gate_count (θ : ℝ) :
    (parityPhaseWord θ).countP (fun g => match g with | .inr _ => true | .inl _ => false) = 4 ∧
    GateCount (reflectionCompile (parityPhaseWord θ)) = 5 ∧
    QueryCount (reflectionCompile (parityPhaseWord θ)) = 0 := by
  rw [gateCount_reflectionCompile, queryCount_reflectionCompile]
  exact ⟨rfl, rfl, rfl⟩

private theorem diagonal_wire (n : ℕ) (t : Fin n) (f : Bool → ℂ) :
    wireGate n t (Matrix.diagonal f) = Matrix.diagonal (fun x : Reg n => f (x t)) := by
  classical
  ext x y
  rw [wireGate_apply]
  by_cases h : x = y
  · subst y
    simp
  · by_cases hrest : ∀ i : Fin n, i ≠ t → x i = y i
    · have ht : x t ≠ y t := by
        intro ht
        apply h
        funext i
        by_cases hi : i = t
        · simpa [hi] using ht
        · exact hrest i hi
      simp [h, ht]
    · simp [hrest, h]

private theorem phase_wire_ket (θ : ℝ) (x : Reg 3) :
    ApplyGate (wireGate 3 (2 : Fin 3) (Matrix.diagonal (centeredPhase θ))) (Ket x) =
      centeredPhase θ (x 2) • Ket x := by
  rw [diagonal_wire]
  rw [applyGate_diagonal (I := Reg 3)]
  funext y
  by_cases h : y = x
  · subst y
    simp [Qatlib.Foundations.PureStateMath.Ket]
  · simp [Qatlib.Foundations.PureStateMath.Ket, h]

private theorem uncompute_word (x : Reg 3) :
    Function.update (Function.update (Function.update (Function.update x 2 (x 2 ^^ x 0))
       2 ((x 2 ^^ x 0) ^^ x 1)) 2 (((x 2 ^^ x 0) ^^ x 1) ^^ x 1))
       2 ((((x 2 ^^ x 0) ^^ x 1) ^^ x 1) ^^ x 0) = x := by
  funext i
  by_cases hi : i = 2
  · subst i
    simp only [Function.update_self]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
  · simp [Function.update_of_ne hi]

/-- The actual CNOT ladder and reverse ladder preserve all basis bits and
apply the eigenphase selected by the parity of the three data bits. -/
theorem parity_phase_run_ket (θ : ℝ) (x : Reg 3) :
    Run 1 (reflectionCompile (parityPhaseWord θ)) (Ket x) =
      centeredPhase θ ((x 2 ^^ x 0) ^^ x 1) • Ket x := by
  simp only [parityPhaseWord, reflectionCompile, reflectionGateMatrix, List.map_cons, List.map_nil,
    run_gate, run_nil]
  rw [applyGate_cnotGate_ket 3 0 2 (by decide),
      applyGate_cnotGate_ket 3 1 2 (by decide), phase_wire_ket,
      reflectionApplyGate_smul, applyGate_cnotGate_ket 3 1 2 (by decide),
      reflectionApplyGate_smul, applyGate_cnotGate_ket 3 0 2 (by decide)]
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  rw [uncompute_word]

end Qatlib.Papers.BKFermion17.GateWords
