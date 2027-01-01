/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.TreeFlags
public import Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase

@[expose] public section

/-!
# Reference phase by an arbitrary tree of fresh ANDs

A single variable-angle rotation acts on the output of the tree.
The data wires start and finish in their original orientation. For
both coherent reversal and measurement with feed-forward the work
wires return to zero. This includes the occupied root wire.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.TreePhase

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Papers.RiemannQITE25.MainResults.BinaryReduction
open Qatlib.Papers.RiemannQITE25.MainResults.TreeFlags
open Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase

variable {n : ℕ} (s : Schedule n)

/-- The input to the tree after complementing the data bits. -/
def start (x : Reg n) : Reg (n + (n - 1)) :=
  (reflectionSplit n).symm (fun i => !(x i), fun _ => false)

/-- The clean embedding supplies all the required zero targets. -/
theorem clean (x : Reg n) (j : Merge (n + (n - 1))) (hj : j ∈ s.ops) :
    start x j.target = false := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp (s.workspace j hj)
  rw [← hi, start, reflectionJoin_work]

/-- The predicate on the output flag is exactly the all-zero test. -/
theorem root_zero (x : Reg n) : run s.ops (start x) s.root = true ↔ x = zeroAddress n := by
  rw [predicate s.reduces, data]
  constructor
  · intro h
    funext i
    have hi := h (reflectionDataWire n i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    simpa [start, zeroAddress] using hi
  · rintro rfl k hk
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
    simp [start, zeroAddress]

/-- The only variable-angle gate in either implementation. -/
def prefixWord (r : ℝ) : List (ReflectionGate (n + (n - 1))) :=
  reflectionDataFlips n ++ forward s.ops ++ [.inl (s.root, Rz r)]

/-- Exact action of the gate on the computed root. -/
theorem prefix_basis (r : ℝ) (x : Reg n) :
    Run 1 (reflectionCompile (prefixWord s r)) (reflectionEmbed n (Ket x)) =
      (if x = zeroAddress n then Complex.exp ((r : ℂ) * Complex.I) else 1) •
        Ket (run s.ops (start x)) := by
  rw [prefixWord, reflectionEmbed_ket]
  simp only [reflectionCompile_append, run_append]
  have hs : start x = (reflectionSplit n).symm (fun i => !(x i), fun _ => false) := rfl
  rw [reflectionDataFlips_action, ← hs,
    (compute_erase s.reduces (start x) (clean s x)).1, phase_on_flag]
  simp only [root_zero]

/-- Coherent reversal uses the actual adjoint word. -/
def coherent (r : ℝ) : List (ReflectionGate (n + (n - 1))) :=
  prefixWord s r ++ reflectionAdjoint (forward s.ops) ++ reflectionDataFlips n

private theorem uncompute (x : Reg n) :
    Run 1 (reflectionCompile (reflectionAdjoint (forward s.ops)))
      (Ket (run s.ops (start x))) = Ket (start x) := by
  have hl := (TreeFlags.legal s.reduces).1
  rw [← (compute_erase s.reduces (start x) (clean s x)).1,
    run_reflectionCompile, run_reflectionCompile,
    reflectionAdjoint_matrix _ hl, ApplyGate, ApplyGate, Matrix.mulVec_mulVec]
  have h := (Matrix.mem_unitaryGroup_iff').mp (reflectionProgramMatrix_unitary _ hl)
  rw [Matrix.star_eq_conjTranspose] at h
  rw [h, Matrix.one_mulVec]

/-- The coherent circuit realizes the reference pulse on all inputs. -/
theorem coherent_exact (r : ℝ) (ψ : QState (Reg n)) :
    Run 1 (reflectionCompile (coherent s r)) (reflectionEmbed n ψ) =
      reflectionEmbed n (ApplyGate (referenceMatrix n r) ψ) := by
  rw [state_ket_expansion ψ]
  simp only [reflectionEmbed_sum, reflectionEmbed_smul, run_reflectionCompile_sum,
    run_reflectionCompile_smul, ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun x _ => congrArg (ψ x • ·) ?_
  change _ = reflectionEmbed n (ApplyGate (referenceMatrix n r) (Ket x))
  rw [coherent, reflectionCompile_append, reflectionCompile_append, run_append, run_append,
    prefix_basis, run_reflectionCompile_smul, uncompute, run_reflectionCompile_smul,
    start, reflectionDataFlips_action, reference_matrix_ket, reflectionEmbed_smul,
    reflectionEmbed_ket]
  simp only [Bool.not_not]

/-- Output on a recorded branch with measurement, reset and corrections. -/
def measured (r : ℝ) (b : Reg s.ops.length) (ψ : QState (Reg n)) :
    QState (Reg (n + (n - 1))) :=
  Run 1 (reflectionCompile (reflectionDataFlips n))
    (ApplyGate (erase s.ops b)
      (Run 1 (reflectionCompile (prefixWord s r)) (reflectionEmbed n ψ)))

private theorem measured_basis (r : ℝ) (b : Reg s.ops.length) (x : Reg n) :
    measured s r b (Ket x) =
      (Real.sqrt 2 : ℂ)⁻¹ ^ s.ops.length •
        reflectionEmbed n (ApplyGate (referenceMatrix n r) (Ket x)) := by
  rw [measured, prefix_basis, reflectionApplyGate_smul,
    (compute_erase s.reduces (start x) (clean s x)).2,
    run_reflectionCompile_smul, run_reflectionCompile_smul,
    start, reflectionDataFlips_action, reference_matrix_ket, reflectionEmbed_smul,
    reflectionEmbed_ket]
  simp only [Bool.not_not]
  exact smul_comm _ _ _

/-- Every record has the same scalar on the desired linear map. -/
theorem measured_exact (r : ℝ) (b : Reg s.ops.length) (ψ : QState (Reg n)) :
    measured s r b ψ =
      (Real.sqrt 2 : ℂ)⁻¹ ^ s.ops.length •
        reflectionEmbed n (ApplyGate (referenceMatrix n r) ψ) := by
  have he : measured s r b ψ = ∑ x, ψ x • measured s r b (Ket x) := by
    conv_lhs => rw [state_ket_expansion ψ]
    simp only [measured, reflectionEmbed_sum, reflectionEmbed_smul, run_reflectionCompile_sum,
      run_reflectionCompile_smul, ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [he]
  conv_rhs => rw [state_ket_expansion ψ]
  simp only [measured_basis, ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul, reflectionEmbed_sum,
    reflectionEmbed_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

end Qatlib.Papers.RiemannQITE25.MainResults.TreePhase
