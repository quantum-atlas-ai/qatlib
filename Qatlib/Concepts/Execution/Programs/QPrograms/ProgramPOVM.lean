/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.ProgramKit
public import Qatlib.Concepts.Circuit.Words.CircuitLang.QueryWords
public import QuantumInfo.Measurements.POVM

@[expose] public section

/-!
# Input measurement of a decoded query program

Pull a decoder's output projectors back through the actual matrix
word. The resulting POVM can be applied to an unknown input, mixed
or pure. The basis grouping uses the decoder of the same program
whose length and query count are available before evaluation.

## Main statements

* `Program.povm` is the input POVM for a unitary oracle.
* `Program.povm_weight` identifies its rank-one trace with the program's
  decoded probability, including the case of an empty output fiber.
* `Program.measure` recovers the library's mixed-state measurement API.

The measurement convention is as in [Watrous2018].

## References

* [Watrous, 2018][Watrous2018]
-/

open Matrix
open scoped Matrix ComplexOrder ComplexConjugate RealInnerProductSpace
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitLang.QueryWords

namespace Qatlib.Concepts.ProgramKit

namespace Effects

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

/-- View a positive matrix as a Hermitian operator. -/
def asHermitian (M : Matrix I I ℂ) (h : M.PosSemidef) : HermitianMat I ℂ :=
  ⟨M, h.isHermitian⟩

/-- Construct a finite POVM from positive matrices resolving the identity. -/
def assemble (E : X → Matrix I I ℂ) (h : ∀ x, (E x).PosSemidef)
    (total : ∑ x, E x = 1) : POVM X I where
  mats x := asHermitian (E x) (h x)
  nonneg x := HermitianMat.zero_le_iff.mpr (h x)
  normalized := by
    apply HermitianMat.ext
    simpa only [HermitianMat.mat_finset_sum, HermitianMat.mat_one] using! total

/-- The positive matrix for one output. -/
def effect (P : POVM X I) (x : X) : Matrix I I ℂ := (P.mats x).mat

/-- Each output acts by a positive semidefinite matrix. -/
theorem positive (P : POVM X I) (x : X) : (effect P x).PosSemidef :=
  HermitianMat.zero_le_iff.mp (P.nonneg x)

/-- The sum rule in the matrix representation. -/
theorem total (P : POVM X I) : ∑ x, effect P x = 1 := by
  unfold effect
  rw [← HermitianMat.mat_finset_sum, P.normalized, HermitianMat.mat_one]

/-- The complex trace before taking the real part. Keeping the imaginary
part explicit is useful when multiplying probabilities on tensor factors. -/
def weight (P : POVM X I) (v : QState I) (x : X) : ℂ :=
  (effect P x * Matrix.vecMulVec v (star v)).trace

/-- Born readout of a general input density matrix. -/
theorem measure [DecidableEq X] (P : POVM X I) (ρ : MState I) (x : X) :
    ((P.measure ρ) x : ℝ) = (effect P x * ρ.m).trace.re := by
  change inner ℝ (P.mats x) ρ.M = _
  rw [HermitianMat.inner_eq_re_trace]
  rfl

end Effects

namespace Program

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
variable (p : Program I X) {U : Matrix I I ℂ}

/-- A diagonal projector on the basis states assigned a fixed output label. -/
def fiberProjector (x : X) : Matrix I I ℂ :=
  diagonal (fun i => if p.decode i = x then 1 else 0)

omit [Fintype X] in
/-- Positivity of every decoder fiber. -/
theorem fiberProjector_pos (x : X) : (p.fiberProjector x).PosSemidef := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  split <;> simp

/-- The decoder gives a partition, with no surjectivity assumption. -/
theorem sum_fiberProjector : ∑ x, p.fiberProjector x = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [fiberProjector, Matrix.sum_apply]
  simp [fiberProjector, Matrix.sum_apply, h]

/-- The POVM of the entire bound query word, acting on its input. -/
noncomputable def povm (hU : U ∈ Matrix.unitaryGroup I ℂ) : POVM X I :=
  let W := Denote U p.word
  Effects.assemble (fun x => Wᴴ * p.fiberProjector x * W)
    (fun x => (p.fiberProjector_pos x).conjTranspose_mul_mul_same _) (by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_fiberProjector, Matrix.mul_one]
      exact Matrix.mem_unitaryGroup_iff'.mp (denote_unitary _ hU p.unitary))

/-- Read out the decoded probability directly as the input effect trace. -/
theorem povm_weight (hU : U ∈ Matrix.unitaryGroup I ℂ) (v : QState I) (x : X) :
    Effects.weight (p.povm hU) v x = (p.prob U v x : ℂ) := by
  let W := Denote U p.word
  let P := p.fiberProjector x
  change ((Wᴴ * P * W) * vecMulVec v (star v)).trace = _
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc P, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose,
    star_star]
  rw [prob, run, run_denote, MeasureProb, Finset.sum_filter, Complex.ofReal_sum]
  unfold P fiberProjector
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.vecMulVec_apply,
    Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [BornProb, ApplyGate, W]

/-- The mixed-state measurement of the pulled-back POVM agrees with
the original program on a pure input. -/
theorem measure (hU : U ∈ Matrix.unitaryGroup I ℂ) (v : _root_.Ket I) (x : X) :
    (((p.povm hU).measure (MState.pure v)) x : ℝ) = p.prob U (v : I → ℂ) x := by
  rw [Effects.measure]
  change (Effects.weight (p.povm hU) (v : I → ℂ) x).re = _
  rw [p.povm_weight, Complex.ofReal_re]

end Program
end Qatlib.Concepts.ProgramKit
