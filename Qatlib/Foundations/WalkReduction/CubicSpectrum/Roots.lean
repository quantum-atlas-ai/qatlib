/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.NeZero
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Basic.FunLike.Equiv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Defs
public import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice
import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Linarith.Preprocessing
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UniformSpace.Defs

@[expose] public section

/-!
# Cubic roots near the critical walk energy

This module defines the critical coupling `gammaC`, the scalar energy `Er`, the reduced matrix
`Hred0`, and its signed characteristic expression `charPoly`. Explicit polynomial evaluations
and sign bounds produce a real root within `54 / n ^ 2` of `-1 - 1 / (2 * n)` for `n ≥ 6`.

The theorem `critical_degeneracy` pairs this nearby-root estimate with the exact formula for
`Er` at the critical coupling.

The mathematical background is discussed in [Wong2016].

## Main statements

* `charPoly_eq_det`: relates the cubic expression to the matrix determinant.
* `lambda_u_exists`: proves existence of the nearby real root.
* `critical_degeneracy`: combines the critical scalar energy and cubic-root estimates.

## References

* [Wong, 2016][Wong2016]
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Matrix
open scoped BigOperators

namespace Qatlib.Foundations.WalkReduction.CubicSpectrum

/-- The critical coupling `1 / (3 * n) + 7 / (6 * n ^ 2)`. -/
def gammaC (n : ℝ) : ℝ := 1 / (3 * n) + 7 / (6 * n ^ 2)

/-- The scalar energy `-γ * (3 * n - 9)`. -/
def Er (γ n : ℝ) : ℝ := -γ * (3 * n - 9)

/-- For nonzero `n`, the critical scalar energy equals `-1 - 1 / (2 * n) + 21 / (2 * n ^ 2)`.
See [Wong2016]. -/
theorem Er_at_critical {n : ℝ} (hn : n ≠ 0) :
    Er (gammaC n) n = -1 - 1 / (2 * n) + 21 / (2 * n ^ 2) := by
  unfold Er gammaC
  field_simp [hn]
  ring

/-- The critical coupling at `n = 100` equals `69 / 20000`. See [Wong2016]. -/
theorem gammaC_100 : gammaC 100 = 69 / 20000 := by
  unfold gammaC
  norm_num

/-- The explicit symmetric three-dimensional reduced Hamiltonian with diagonal entries `-1`, `-γ
* (2 * n - 17)`, and `-γ * (n - 2)` and the specified square-root couplings. -/
def Hred0 (γ n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ -1, 0, -(γ * Real.sqrt (3 * n));
      0, -(γ * (2 * n - 17)), -(γ * (-2 * Real.sqrt (2 * n)));
      -(γ * Real.sqrt (3 * n)), -(γ * (-2 * Real.sqrt (2 * n))), -(γ * (n - 2)) ]

/-- The explicit real cubic expression in `lam` used to locate eigenvalues of `Hred0`. -/
def charPoly (γ lam n : ℝ) : ℝ :=
  -lam ^ 3 - (3 * γ * n - 19 * γ + 1) * lam ^ 2
    + γ * (19 - 34 * γ - 2 * γ * n ^ 2 + n * (32 * γ - 3)) * lam
    + γ ^ 2 * (-34 + n * (29 - 51 * γ) + n ^ 2 * (-2 + 6 * γ))

/-- For nonnegative `n`, the determinant of `lam * 1 - Hred0 γ n` equals the negative of
`charPoly γ lam n`. See [Wong2016]. -/
theorem charPoly_eq_det {γ lam n : ℝ} (hn : 0 ≤ n) :
    (Matrix.scalar (Fin 3) lam - Hred0 γ n).det = -charPoly γ lam n := by
  rw [Matrix.det_fin_three]
  simp [Matrix.scalar_apply, Hred0]
  unfold charPoly
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hn]
  ring

/-- For positive `n`, evaluate the cubic at the critical coupling and center `-1 - 1 / (2 * n)`
as the displayed negative rational function of `n`. -/
theorem charPoly_at_critical_closed {n : ℝ} (hn : 0 < n) :
    charPoly (gammaC n) (-1 - 1 / (2 * n)) n =
      -(4729798656 * n ^ 3 + 50415353856 * n ^ 2 + 243423387648 * n + 223859220480)
        / (3869835264 * n ^ 5) := by
  unfold charPoly gammaC
  field_simp [hn.ne']
  ring

/-- For `n ≥ 6`, the absolute cubic residual at the critical coupling and center `-1 - 1 / (2 *
n)` is at most `135 / n ^ 2`. -/
theorem residual_bound {n : ℝ} (hn : 6 ≤ n) :
    |charPoly (gammaC n) (-1 - 1 / (2 * n)) n| ≤ 135 / n ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hnp : (0 : ℝ) < n ^ 2 := by positivity
  rw [charPoly_at_critical_closed hn0]
  have hQ : 0 < 4729798656 * n ^ 3 + 50415353856 * n ^ 2 + 243423387648 * n + 223859220480 := by
    positivity
  have hden : 0 < 3869835264 * n ^ 5 := by positivity
  rw [show -(4729798656 * n ^ 3 + 50415353856 * n ^ 2 + 243423387648 * n + 223859220480) /
         (3869835264 * n ^ 5) =
       -((4729798656 * n ^ 3 + 50415353856 * n ^ 2 + 243423387648 * n + 223859220480) /
         (3869835264 * n ^ 5)) by ring,
    abs_neg, abs_of_pos (div_pos hQ hden), div_le_div_iff₀ hden hnp]
  have hmain : 4729798656 * n ^ 3 + 50415353856 * n ^ 2 + 243423387648 * n + 223859220480
      ≤ 522427760640 * n ^ 3 := by
    nlinarith [hn, sq_nonneg n, sq_nonneg (n - 6),
      mul_nonneg (sq_nonneg (n - 6)) (by linarith : (0 : ℝ) ≤ n - 6)]
  have hstep : (4729798656 * n ^ 3 + 50415353856 * n ^ 2 + 243423387648 * n + 223859220480)
        * n ^ 2 ≤ 522427760640 * n ^ 5 := by
    have := mul_le_mul_of_nonneg_right hmain (le_of_lt hnp)
    nlinarith [this]
  nlinarith [hstep]

/-- For positive `n`, evaluate the cubic at the critical coupling and `10 / n ^ 2` below the
center as the displayed rational function with positive coefficients. -/
lemma charPoly_at_minus_ten_closed {n : ℝ} (hn : 0 < n) :
    charPoly (gammaC n) (-1 - 1 / (2 * n) - 10 / n ^ 2) n =
      (72 * n ^ 4 + 382 * n ^ 3 + 7971 * n ^ 2 + 30675 * n + 264920) / (72 * n ^ 6) := by
  unfold charPoly gammaC
  field_simp [hn.ne']
  ring

/-- For positive `n`, evaluate the cubic at the critical coupling and `10 / n ^ 2` above the
center as the negative of the displayed quartic divided by `72 * n ^ 6`. -/
lemma charPoly_at_plus_ten_closed {n : ℝ} (hn : 0 < n) :
    charPoly (gammaC n) (-1 - 1 / (2 * n) + 10 / n ^ 2) n =
      -(248 * n ^ 4 + 2258 * n ^ 3 + 2629 * n ^ 2 - 23395 * n - 54280) / (72 * n ^ 6) := by
  unfold charPoly gammaC
  field_simp [hn.ne']
  ring

/-- For `n ≥ 6`, the quartic `248 * n ^ 4 + 2258 * n ^ 3 + 2629 * n ^ 2 - 23395 * n - 54280` is
positive. -/
lemma quartic_ten_pos {n : ℝ} (hn : 6 ≤ n) :
    0 < 248 * n ^ 4 + 2258 * n ^ 3 + 2629 * n ^ 2 - 23395 * n - 54280 := by
  nlinarith [hn, sq_nonneg (n - 6),
    mul_nonneg (sq_nonneg (n - 6)) (by linarith : (0 : ℝ) ≤ n - 6),
    mul_nonneg (mul_nonneg (sq_nonneg (n - 6)) (by linarith : (0 : ℝ) ≤ n - 6))
      (by linarith : (0 : ℝ) ≤ n - 6)]

/-- For `n ≥ 6`, the cubic at `gammaC n` has a real zero within `54 / n ^ 2` of `-1 - 1 / (2 *
n)`. -/
theorem lambda_u_exists {n : ℝ} (hn : 6 ≤ n) :
    ∃ lam : ℝ, charPoly (gammaC n) lam n = 0 ∧ |lam - (-1 - 1 / (2 * n))| ≤ 54 / n ^ 2 := by
  have hn0 : 0 < n := by linarith
  set x0 : ℝ := -1 - 1 / (2 * n) with hx0
  have hden : 0 < 72 * n ^ 6 := by positivity
  have hleft_pos : 0 < charPoly (gammaC n) (x0 - 10 / n ^ 2) n := by
    rw [show x0 - 10 / n ^ 2 = -1 - 1 / (2 * n) - 10 / n ^ 2 by rw [hx0]]
    rw [charPoly_at_minus_ten_closed hn0]
    apply div_pos _ hden
    positivity
  have hright_neg : charPoly (gammaC n) (x0 + 10 / n ^ 2) n < 0 := by
    rw [show x0 + 10 / n ^ 2 = -1 - 1 / (2 * n) + 10 / n ^ 2 by rw [hx0]]
    rw [charPoly_at_plus_ten_closed hn0]
    have hq : 0 < 248 * n ^ 4 + 2258 * n ^ 3 + 2629 * n ^ 2 - 23395 * n - 54280 :=
      quartic_ten_pos hn
    have : -(248 * n ^ 4 + 2258 * n ^ 3 + 2629 * n ^ 2 - 23395 * n - 54280) / (72 * n ^ 6) < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos hq) hden
    exact this
  have hcont : ContinuousOn (fun lam => charPoly (gammaC n) lam n)
      (Set.Icc (x0 - 10 / n ^ 2) (x0 + 10 / n ^ 2)) := by
    apply Continuous.continuousOn
    unfold charPoly
    fun_prop
  have hle : x0 - 10 / n ^ 2 ≤ x0 + 10 / n ^ 2 := by
    have hpos : 0 < 10 / n ^ 2 := by positivity
    linarith
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (charPoly (gammaC n) (x0 + 10 / n ^ 2) n)
      (charPoly (gammaC n) (x0 - 10 / n ^ 2) n) :=
    ⟨le_of_lt hright_neg, le_of_lt hleft_pos⟩
  obtain ⟨lam, hlam_mem, hlam_zero⟩ :=
    intermediate_value_Icc' hle hcont hzero_mem
  refine ⟨lam, hlam_zero, ?_⟩
  have hdist : |lam - x0| ≤ 10 / n ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [hlam_mem.1, hlam_mem.2]
  have hten : 10 / n ^ 2 ≤ 54 / n ^ 2 := by
    apply div_le_div_of_nonneg_right (by norm_num : (10 : ℝ) ≤ 54) (by positivity)
  exact le_trans hdist hten

/-- For `n ≥ 6`, the critical scalar energy is `-1 - 1 / (2 * n) + 21 / (2 * n ^ 2)` and the
cubic has a real zero within `54 / n ^ 2` of `-1 - 1 / (2 * n)`. -/
theorem critical_degeneracy {n : ℝ} (hn : 6 ≤ n) :
    Er (gammaC n) n = -1 - 1 / (2 * n) + 21 / (2 * n ^ 2) ∧
      ∃ lam : ℝ, charPoly (gammaC n) lam n = 0 ∧ |lam - (-1 - 1 / (2 * n))| ≤ 54 / n ^ 2 :=
  ⟨Er_at_critical (by linarith), lambda_u_exists hn⟩

end Qatlib.Foundations.WalkReduction.CubicSpectrum
