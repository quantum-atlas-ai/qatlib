/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagLowerBound
public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.BranchUnitary.Defs
import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.GateVocabulary

@[expose] public section

/-!
# Sharpness of the separate-flag lower bound

Three interactions suffice: Hadamard controlled by the second bit,
Z controlled by the first bit, and the same controlled Hadamard again.
On a zero target only the `11` branch writes one. The negative result
of a Hadamard measurement then requires one CZ. This supplies an
explicit minimizer within the arbitrary two-qubit layer model as well
as a comparison with the three-CNOT words proved in `TreePhase`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagOptimal

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.MatrixGeometry.BranchUnitary
open Qatlib.Concepts.GateVocabulary.GateVocab (hadamard_z_conjugation)
open Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction
open Qatlib.Papers.RiemannQITE25.MainResults.FlagLayers
open Qatlib.Papers.RiemannQITE25.MainResults.FlagLimit
open Qatlib.Papers.RiemannQITE25.MainResults.FlagFeedback
open Qatlib.Papers.RiemannQITE25.MainResults.FlagLowerBound
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open Qatlib.Papers.RiemannQITE25.MainResults.BinaryReduction

/-- A controlled one-qubit gate, with the first wire as control. -/
def ctrl (V : Single) : Double :=
  let U (b : Bool) : Matrix Bool Bool ℂ := if b then V.val else 1
  exchange ⟨controlled U, controlled_unitary U (by
    rintro (_|_)
    · exact Submonoid.one_mem _
    · exact V.property)⟩

private def byControl (U : Pair → Matrix Bool Bool ℂ) : Operator :=
  Matrix.of fun y x => if y.1 = x.1 then U y.1 y.2 x.2 else 0

private theorem compose (U V : Pair → Matrix Bool Bool ℂ) :
    byControl U * byControl V = byControl (fun i => U i * V i) := by
  ext ⟨y,t⟩ ⟨x,u⟩
  simp [Matrix.mul_apply, byControl, Fintype.sum_prod_type, mul_ite, ite_mul]
  split <;> simp_all

private theorem second (V : Single) :
    layer (.second (ctrl V) 1) = byControl (fun x => if x.2 then V.val else 1) := by
  ext ⟨⟨i,j⟩,t⟩ ⟨⟨k,l⟩,u⟩
  change ((1 : Matrix Bool Bool ℂ) i k) *
    (if j = l then (if j then V.val else 1) t u else 0) = _
  simp [byControl, Matrix.one_apply, Prod.mk.injEq, ite_and]
  split_ifs <;> rfl

private theorem first (V : Single) :
    layer (.first (ctrl V) 1) = byControl (fun x => if x.1 then V.val else 1) := by
  ext ⟨⟨i,j⟩,t⟩ ⟨⟨k,l⟩,u⟩
  change ((1 : Matrix Bool Bool ℂ) j l) *
    (if i = k then (if i then V.val else 1) t u else 0) = _
  simp [byControl, Matrix.one_apply, Prod.mk.injEq, ite_and]

/-- Three controlled operations in chronological order. -/
def gates : List Layer :=
  [.second (ctrl ⟨Hadamard,hadamard_unitary⟩) 1,
   .first (ctrl ⟨PauliZ,pauliZ_unitary⟩) 1,
   .second (ctrl ⟨Hadamard,hadamard_unitary⟩) 1]

/-- The clean-target restriction has no residual phase. -/
theorem action (x y : Pair) (t : Bool) :
    slices (compute gates) t y x = if y = x ∧ t = (x.1 && x.2) then 1 else 0 := by
  rw [gates, compute, compute, compute, compute, Matrix.one_mul, second, first,
    compose, compose]
  by_cases h : y = x
  · subst y
    obtain ⟨a,b⟩ := x
    cases a <;> cases b <;>
      simp only [slices, byControl, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte,
        Matrix.one_mul, Matrix.mul_one, hadamard_mul_self, hadamard_z_conjugation] <;>
      cases t <;> simp [PauliZ, PauliX, permMatrix]
  · simp [slices, byControl, h]

/-- A single corrective CZ on the negative measurement result. -/
def feedbackWord (b : Bool) : List Action :=
  if b then [.joint (Matrix.diagonal fun x => if x.1 && x.2 then -1 else 1)] else []

/-- The post-correction branch operator is the same scalar identity
on both results, including inputs in superposition. -/
theorem feedback_exact (b : Bool) :
    Restores b (fun _ => 1) (correction (feedbackWord b)) := by
  refine ⟨(Real.sqrt 2 : ℂ)⁻¹, inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)), ?_⟩
  ext i j
  cases b <;> simp [feedbackWord, correction, Matrix.mul_diagonal, factor,
    measureReset, Hadamard, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> simp_all

/-- A concrete implementation of the separate AND protocol. -/
def block : Block where
  gates := gates
  phase := fun _ => 1
  fixes := feedbackWord
  unit := fun _ => norm_one
  forward := action
  inverse := feedback_exact

/-- The exact expected two-qubit cost is attained. -/
theorem block_cost : cost block = 7 / 2 := by
  norm_num [cost, block, gates, Fintype.sum_bool, feedbackWord, count]

/-- Every binary schedule admits the same minimizer, attaining precisely
the cost of the explicit CNOT circuit and its measured erasure. -/
theorem sharp {n : ℕ} (hn : 2 ≤ n) (s : Schedule n) (r : ℝ)
    {ψ : QState (Reg n)} (hψ : Normalized ψ) :
    total s (fun _ => block) = TreeCost.expected s r ψ ∧
    ∀ p, total s (fun _ => block) ≤ total s p := by
  have h : total s (fun _ => block) = TreeCost.expected s r ψ := by
    rw [TreeCost.average s r hψ (by omega), total]
    simp only [block_cost, List.map_const', List.sum_replicate, nsmul_eq_mul,
      merge_count]
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    ring
  exact ⟨h, fun p => h.le.trans (comparison hn s r hψ p).2⟩

end Qatlib.Papers.RiemannQITE25.MainResults.FlagOptimal
