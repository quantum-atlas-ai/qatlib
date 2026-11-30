/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.TensorRegisters.HadamardReadout.DirectSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.NormNum

/-!
# Hadamard readout on complex target states

A two-dimensional pair with an overlap having nonzero real and imaginary parts checks
the bias and its change under a phase rotation. A phase-only state checks the two
conditional bit distributions used in the lattice algorithm.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped ComplexInnerProductSpace
open Qatlib.Foundations.TensorRegisters.HadamardReadout

namespace QatlibTests.HadamardReadoutRegression

/-- The first basis vector of a two-dimensional target register. -/
noncomputable def basisTarget : WithLp 2 (ℂ × ℂ) :=
  WithLp.toLp 2 (1, 0)

/-- A complex target with a nonzero component in the orthogonal basis direction. -/
noncomputable def mixedTarget : WithLp 2 (ℂ × ℂ) :=
  WithLp.toLp 2 ((1 + 2 * Complex.I) / 3, 2 / 3)

/-- The first basis vector is normalized in the Euclidean norm. -/
theorem norm_basisTarget : ‖basisTarget‖ = 1 := by
  simp [basisTarget]

/-- The mixed target is normalized in the Euclidean norm. -/
theorem norm_mixedTarget : ‖mixedTarget‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [mixedTarget, WithLp.toLp_fst, WithLp.toLp_snd, Complex.sq_norm]
  norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im]

/-- The two-dimensional inputs have complex overlap (1 + 2i)/3. -/
theorem input_overlap : ⟪basisTarget, mixedTarget⟫ = (1 + 2 * Complex.I) / 3 := by
  simp [basisTarget, mixedTarget, RCLike.inner_apply]

/-- The two distinct branches produce biased outcomes and the phase rotation changes that bias. -/
theorem mixed_target_readout :
    branchWeight (hadamard (equalBranches basisTarget mixedTarget)) false = 2 / 3 ∧
    branchWeight (hadamard (equalBranches basisTarget mixedTarget)) true = 1 / 3 ∧
    branchWeight (hadamard (equalBranches basisTarget (Complex.I • mixedTarget))) true = 5 / 6 := by
  rw [zero_probability _ _ norm_basisTarget norm_mixedTarget,
    one_probability _ _ norm_basisTarget norm_mixedTarget,
    one_probability_phase _ _ norm_basisTarget norm_mixedTarget _ Complex.norm_I, input_overlap]
  norm_num [Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im]

/-- The actual joint-state measurement projection has the corresponding one-outcome weight. -/
theorem mixed_target_projected_norm :
    ‖WithLp.toLp 2 ((0 : WithLp 2 (ℂ × ℂ)),
      (hadamard (equalBranches basisTarget mixedTarget)).snd)‖ ^ 2 = 1 / 3 :=
  (branchWeight_eq_projected_norm_sq _ true).symm.trans mixed_target_readout.2.1

/-- Both outcomes of the concrete mixed-target experiment are valid probabilities. -/
theorem mixed_target_probability_bounds (b : Bool) :
    branchWeight (hadamard (equalBranches basisTarget mixedTarget)) b ∈ Set.Icc (0 : ℝ) 1 :=
  probability_mem_Icc _ _ norm_basisTarget norm_mixedTarget b

/-- The concrete readout weights sum to one in the joint-state norm model. -/
theorem mixed_target_probability_sum :
    branchWeight (hadamard (equalBranches basisTarget mixedTarget)) false +
      branchWeight (hadamard (equalBranches basisTarget mixedTarget)) true = 1 :=
  probability_sum _ _ norm_basisTarget norm_mixedTarget

/-- The standard phase and its extra factor of i give the cosine and sine readout laws
of the phase-only qubit. -/
theorem phase_only_readout (θ : ℝ) :
    branchWeight (hadamard (equalBranches (1 : ℂ) (Complex.exp (θ * Complex.I)))) true =
      (1 - Real.cos θ) / 2 ∧
    branchWeight (hadamard (equalBranches (1 : ℂ) (Complex.I * Complex.exp (θ * Complex.I)))) true =
      (1 + Real.sin θ) / 2 := by
  have hphase := Complex.norm_exp_ofReal_mul_I θ
  have hinner (z : ℂ) : ⟪(1 : ℂ), z⟫ = z := by simp [RCLike.inner_apply]
  constructor
  · rw [one_probability _ _ norm_one hphase, hinner, Complex.exp_ofReal_mul_I_re]
  · change branchWeight (hadamard
      (equalBranches (1 : ℂ) (Complex.I • Complex.exp (θ * Complex.I)))) true = _
    rw [one_probability_phase _ _ norm_one hphase _ Complex.norm_I, hinner, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, sub_neg_eq_add,
      Complex.exp_ofReal_mul_I_im]

end QatlibTests.HadamardReadoutRegression
