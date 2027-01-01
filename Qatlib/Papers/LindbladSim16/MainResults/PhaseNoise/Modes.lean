/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Separation

@[expose] public section

/-!
# All coherence modes of the zero-Hamiltonian Z-string family
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W I J : Type} {n m a b k g : ℕ} {t : ℝ}

variable [Fintype W]

/-- Character of a sign string on the occupied bits of a data basis vector. -/
def phase (s : SignCube W) (i : Fin (dim W)) : ℝ :=
  character ((basis W).symm i) s

/-- Multiplier of a single coherence under a Pauli conjugation. -/
def mode (s : SignCube W) (i j : Fin (dim W)) : ℝ := phase s i * phase s j

theorem mode_abs (s : SignCube W) (i j : Fin (dim W)) : |mode s i j| = 1 := by
  rw [mode,abs_mul,phase,phase,character_abs,character_abs,one_mul]

/-- Exact action on a general matrix unit, including diagonal entries. -/
theorem conjugate (s : SignCube W) (i j : Fin (dim W)) :
    string s * single i j 1 * (string s)ᴴ = (mode s i j:ℂ) • single i j 1 := by
  rw [string_hermitian]
  ext x y
  rw [string,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hx : x = i
  · subst x
    by_cases hy : y = j
    · subst y
      simp [mode,phase]
    · simp [Ne.symm hy]
  · simp [Ne.symm hx]

variable (s : Fin m → SignCube W)

/-- Average multiplier of the jump part before subtracting the loss term. -/
def average (i j : Fin (dim W)) := (∑ p, mode (s p) i j) / m

theorem gain_unit (i j : Fin (dim W)) :
    gain (input s).spec.jump (single i j 1) = (average s i j:ℂ) • single i j 1 := by
  rw [gain_apply]
  simp only [input_jump,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,conjugate,← Finset.sum_smul,
    ← Finset.mul_sum,average,div_eq_inv_mul]
  rw [←mul_assoc,←sq,←Complex.ofReal_pow,factor_square,Complex.ofReal_mul,Complex.ofReal_sum]

theorem generator_unit (hm : 0 < m) (i j : Fin (dim W)) :
    lindbladApply (input s).spec.model (single i j 1) =
      ((average s i j - 1 : ℝ):ℂ) • single i j 1 := by
  change (input s).spec.generator (single i j 1) = _
  rw [input_generator _ hm,gain_unit,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]

/-- Every coherence evolves by its own exponential, for arbitrary
nonnegative total time and every nonempty list of Z strings. -/
theorem flow_unit (hm : 0 < m) (ht : 0 ≤ t) (i j : Fin (dim W)) :
    (input s).spec.flow t ht (single i j 1) =
      (Real.exp (t*(average s i j - 1)):ℂ) • single i j 1 := by
  have he := lindbladSemigroup_eigenmode _ _ _ (generator_unit s hm i j) t
  rw [←Complex.ofReal_mul,←Complex.ofReal_exp] at he
  exact he

end Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise
