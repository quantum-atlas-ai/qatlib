/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
public import Qatlib.Papers.RiemannQITE25.MainResults.Word
public import Qatlib.Papers.RiemannQITE25.MainResults.GateCount.SourceGateCount
import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.EvolutionBridge

@[expose] public section

/-!
# Compiling the all-zero reference phase

The diagonal pulse in the recursion of arXiv:2504.01065v1, Equation (12),
can be executed with one variable phase gate and `6n - 6` CNOTs. Flip the
data, compute the conjunction on clean work wires, rotate the last flag,
and undo both computations. This proves the count on an explicit local
implementation of the reflection. It does not count the other operations
of the recursive preparation or identify a particular compiler build.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
open Qatlib.Papers.RiemannQITE25.MainResults.DBQITERecursion
open Qatlib.Papers.RiemannQITE25.MainResults.Word
open scoped Matrix

/-- The unambiguous all-zero label on the data register. -/
def zeroAddress (n : ℕ) : Reg n := fun _ => false

/-- The all-zero phase pulse in the matrix semantics of the unfolded word. -/
def referenceMatrix (n : ℕ) (r : ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  (pulse (reference_hermitian (zeroAddress n)) r).val

/-- The exact action of the exponential on each data basis state. -/
theorem reference_matrix_ket (n : ℕ) (r : ℝ) (x : Reg n) :
    ApplyGate (referenceMatrix n r) (Ket x) =
      (if x = zeroAddress n then Complex.exp ((r : ℂ) * Complex.I) else 1) • Ket x := by
  have hz : (Pi.single (zeroAddress n) (1 : ℂ)) = Ket (zeroAddress n) := by
    funext j
    simp [Pi.single_apply, Qatlib.Foundations.PureStateMath.Ket]
  rw [referenceMatrix, pulse_matrix, hz, ApplyGate]
  have h := Reflection.outerProduct_mulVec (Ket (zeroAddress n)) (Ket x)
  rw [inner_ket_ket] at h
  by_cases he : x = zeroAddress n
  · subst x
    rw [ite_eq_left rfl]
    apply Qatlib.Papers.AnalogDigital96.MainResults.matrix_exp_mulVec_of_eigen
    rw [Matrix.smul_mulVec]
    simpa only [↓reduceIte, one_smul, outer, Reflection.outerProduct] using
      congrArg (fun v => ((r : ℂ) * Complex.I) • v) h
  · rw [ite_eq_right he, ← Complex.exp_zero]
    apply Qatlib.Papers.AnalogDigital96.MainResults.matrix_exp_mulVec_of_eigen
    rw [Matrix.smul_mulVec, zero_smul]
    rw [ite_eq_right (Ne.symm he), zero_smul] at h
    change ((r : ℂ) * Complex.I) •
      (Reflection.outerProduct (Ket (zeroAddress n)) *ᵥ Ket x) = 0
    rw [h, smul_zero]

/-- The unique flag addressed by the variable-angle gate. -/
def lastFlag (n : ℕ) (hn : 2 ≤ n) : Fin (n + (n - 1)) :=
  reflectionWorkWire n ⟨n - 2, by omega⟩

/-- A reversible realization of the reference phase on `n` data wires and
`n - 1` clean work wires. Only the middle gate depends on the angle. -/
def phaseProgram (n : ℕ) (hn : 2 ≤ n) (r : ℝ) : List (ReflectionGate (n + (n - 1))) :=
  reflectionDataFlips n ++ ladder n (n - 1) ++ [.inl (lastFlag n hn, Rz r)] ++
    reflectionAdjoint (ladder n (n - 1)) ++ reflectionDataFlips n

/-- The data bit flips use no entangling gates. -/
theorem flips_cnots (n m : ℕ) : cnots (reflectionFlipPrefix n m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [reflectionFlipPrefix, cnots_append, ih]
    split <;> rfl

/-- The local list contains exactly the measurement-free entangling count
in Section 3.1, and its full length also counts the unary gates. -/
theorem phase_program_cost (n : ℕ) (hn : 2 ≤ n) (r : ℝ) :
    reflectionLegal (phaseProgram n hn r) ∧
    cnots (phaseProgram n hn r) = 6 * n - 6 ∧
    (phaseProgram n hn r).length = 2 * n + 14 * (n - 1) + 1 := by
  have hc := ladder_cost n (n - 1) le_rfl
  have hf : reflectionLegal (reflectionDataFlips n) := reflectionFlipPrefix_legal n n
  have hfl : (reflectionDataFlips n).length = n := reflectionFlipPrefix_length n n le_rfl
  have hfc : cnots (reflectionDataFlips n) = 0 := flips_cnots n n
  have hmid : reflectionLegal ([.inl (lastFlag n hn, Rz r)] :
      List (ReflectionGate (n + (n - 1)))) := by
    intro g hg
    rw [List.mem_singleton] at hg
    subst g
    exact rz_unitary r
  have hm : cnots ([.inl (lastFlag n hn, Rz r)] :
      List (ReflectionGate (n + (n - 1)))) = 0 := rfl
  unfold phaseProgram
  simp only [reflectionLegal_append, List.length_append, List.length_singleton,
    reflectionAdjoint_length, cnots_append, cnots_adjoint, hfc, hm, hfl, hc.1, hc.2]
  have hl := ladder_legal n (n - 1)
  exact ⟨⟨⟨⟨⟨hf, hl⟩, hmid⟩, reflectionAdjoint_legal _ hl⟩, hf⟩, by omega, by omega⟩

/-- The actual CNOT count agrees with the coherent branch of the gate ledger. -/
theorem coherent_ledger_realized (n : ℕ) (hn : 2 ≤ n) (r : ℝ) :
    (cnots (phaseProgram n hn r) : ℚ) = GateCount.dbqiteEntanglingCount n false := by
  rw [(phase_program_cost n hn r).2.1,
    GateCount.dbqite_entangling_count_noMidCircuit n hn, Nat.cast_sub (by omega)]
  norm_num

/-- Rotating one flag multiplies exactly the addresses where it is set. -/
theorem phase_on_flag (N : ℕ) (i : Fin N) (r : ℝ) (x : Reg N) :
    Run 1 (reflectionCompile [.inl (i, Rz r)]) (Ket x) =
      (if x i then Complex.exp ((r : ℂ) * Complex.I) else 1) • Ket x := by
  simp only [reflectionCompile, List.map_cons, List.map_nil, Run, reflectionGateMatrix]
  rw [applyGate_wireGate_ket]
  have hu := Function.update_eq_self i x
  cases he : x i <;> simp only [Rz, Matrix.diagonal_apply, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, zero_smul, add_zero, zero_add] <;>
    rw [he] at hu <;> rw [hu]

/-- After the data flips the final conjunction detects the all-zero input. -/
theorem all_zero_flag (n : ℕ) (hn : 2 ≤ n) (x : Reg n) :
    localAndPrefixBasis n (fun i => !(x i)) (n - 1) (lastFlag n hn) = true ↔
      x = zeroAddress n := by
  rw [lastFlag, localAndPrefixBasis, reflectionJoin_work, ite_eq_left (by dsimp; omega),
    decide_eq_true_eq]
  constructor
  · intro h
    funext i
    simpa [zeroAddress] using h i (by dsimp; omega)
  · rintro rfl
    simp [zeroAddress]

/-- Compute, phase, and uncompute on a single input address. The scratch
register is restored exactly, including on the all-zero address. -/
theorem phase_program_basis (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (x : Reg n) :
    Run 1 (reflectionCompile (phaseProgram n hn r)) (reflectionEmbed n (Ket x)) =
      reflectionEmbed n (ApplyGate (referenceMatrix n r) (Ket x)) := by
  rw [phaseProgram, reference_matrix_ket, reflectionEmbed_smul, reflectionEmbed_ket]
  simp only [reflectionCompile_append, run_append]
  rw [reflectionDataFlips_action, ladder_action n _ le_rfl, phase_on_flag,
    run_reflectionCompile_smul, ladder_uncompute n _ le_rfl, run_reflectionCompile_smul,
    reflectionDataFlips_action]
  simp only [all_zero_flag, Bool.not_not]

/-- The compiled pulse implements the exponential on arbitrary superpositions.
The equality is on the full register, with all work wires back in zero. -/
theorem phase_program_run (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (ψ : QState (Reg n)) :
    Run 1 (reflectionCompile (phaseProgram n hn r)) (reflectionEmbed n ψ) =
      reflectionEmbed n (ApplyGate (referenceMatrix n r) ψ) := by
  conv_lhs => rw [state_ket_expansion ψ]
  rw [reflectionEmbed_sum, run_reflectionCompile_sum]
  simp only [reflectionEmbed_smul, run_reflectionCompile_smul, phase_program_basis]
  conv_rhs => arg 2; arg 2; rw [state_ket_expansion ψ]
  simp only [ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul, reflectionEmbed_sum,
    reflectionEmbed_smul]

end Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase
