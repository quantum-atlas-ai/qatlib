/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.GroupWithZero.NeZero
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Notation.Defs
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Basic.Unique
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Sigma.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Function.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Order.Lattice
public import Mathlib.Order.Notation
public import Mathlib.Order.RelClasses
import Mathlib.Tactic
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
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.UniformSpace.Defs
public import Mathlib.CategoryTheory.Category.Basic

@[expose] public section

/-!
# Oracle problems and dispersing circuit estimates

This module defines finite amplitude vectors, oracle problems, `IsDispersing`, and
`IsPseudoDispersing`. It proves sign-selection and oracle-overlap estimates, transcript-counting
bounds, recurrence and repetition estimates, Fourier row estimates, and elementary properties of
the proposed Pauli weights [HallgrenHarrow2008].

## Main statements

* `lemma10_signs`: chooses signs preserving at least a `2 / π` fraction of the sum of norms.
* `theorem9_quantum_part`: derives a signed overlap bound from pseudo-dispersion.
* `theorem9_classical_lower_bound`: converts an average-success requirement into a query-count
  bound.
* `cyclicQFT_dispersing`: establishes dispersion for the cyclic Fourier matrix.
* `theorem2_superpolynomial_speedup`: packages a polynomial recurrence bound with a conditional
  classical success estimate.

## References

* [Hallgren and Harrow, 2008][HallgrenHarrow2008]
-/

open scoped BigOperators
open MeasureTheory intervalIntegral

namespace Qatlib.Papers.AnyCircuit08.MainResults

/-- Complex-valued amplitudes indexed by `X`. -/
abbrev Amplitude (X : Type) := X → ℂ

/-- The condition that the sum of squared norms of a finite amplitude vector equals one. -/
def IsUnitVector {X : Type} [Fintype X] (ψ : Amplitude X) : Prop :=
  ∑ x, ‖ψ x‖ ^ 2 = 1

/-- The condition that both rows and columns of a finite complex matrix are orthonormal. -/
def IsUnitary {X : Type} [Fintype X] [DecidableEq X] (U : X → X → ℂ) : Prop :=
  (∀ a b, ∑ x, U a x * star (U b x) = if a = b then 1 else 0) ∧
  (∀ x y : X, ∑ a, star (U a x) * U a y = if x = y then 1 else 0)

/-- The complex sign equal to minus one when `f a x` is true and one otherwise. -/
def oracleSign {A X : Type} (f : A → X → Bool) (a : A) (x : X) : ℂ :=
  if f a x then -1 else 1

/-- The amplitude vector obtained by multiplying `oracleSign f a` by the reciprocal square root
of the size of `X`. -/
noncomputable def oracleState {A X : Type} [Fintype X]
    (f : A → X → Bool) (a : A) : Amplitude X :=
  fun x => (1 / (Real.sqrt (Fintype.card X) : ℂ)) * oracleSign f a x

/-- A single-level oracle problem specified by a Boolean function of a secret index and a query
index. -/
structure SingleLevelOracleProblem (A X : Type) where
  f : A → X → Bool

/-- The condition that each secret index has squared oracle-state overlap at least `δ` with the
corresponding row of `U`. -/
def SolvesSingleLevel {A X : Type} [Fintype X]
    (P : SingleLevelOracleProblem A X) (U : A → X → ℂ) (δ : ℝ) : Prop :=
  ∀ a, δ ≤ ‖∑ x, U a x * oracleState P.f a x‖ ^ 2

/-- Data for a recursive oracle problem: its depth, Boolean function, node secrets, and root
answer. -/
structure RecursiveOracleProblem (X A : Type) where
  ℓ : ℕ
  f : A → X → Bool
  secret : List X → A
  answer : Bool

/-- The partial recursive-oracle response: internal nodes require their correct secret, while
leaves at the prescribed depth use a query without a secret. A valid internal root query
returns the stored answer, and other valid queries return the Boolean value determined by
the parent secret. -/
def RecursiveOracleProblem.query {X A : Type} [Inhabited X] [DecidableEq A]
    (P : RecursiveOracleProblem X A) : List X → Option A → Option Bool :=
  fun xs a? =>
    if xs.length < P.ℓ then
      match a? with
      | some a =>
          if xs.length = 0 then
            (if a = P.secret [] then some P.answer else none)
          else
            (if a = P.secret xs then
              some (P.f (P.secret xs.dropLast) xs.getLast!) else none)
      | none => none
    else
      match a? with
      | some _ => none
      | none =>
          if xs.length = P.ℓ then
            some (P.f (P.secret xs.dropLast) xs.getLast!) else none

/-- The condition that at least `card X ^ α` rows have sum of entry norms at least `β * sqrt
(card X)`. -/
def IsDispersing {X : Type} [Fintype X] [DecidableEq X]
    (U : X → X → ℂ) (α β : ℝ) : Prop :=
  ∃ A : Finset X, (A.card : ℝ) ≥ (Fintype.card X : ℝ) ^ α ∧
    ∀ a ∈ A, ∑ x, ‖U a x‖ ≥ β * Real.sqrt (Fintype.card X)

/-- The condition that at least `card X ^ α` output labels possess a unit auxiliary amplitude
vector whose contracted row has sum of norms at least `β * sqrt (card X)`. -/
def IsPseudoDispersing {M W X : Type} [Fintype M] [Fintype W] [Fintype X] [DecidableEq M]
    (U : M → W → X → ℂ) (α β : ℝ) : Prop :=
  ∃ A : Finset M, (A.card : ℝ) ≥ (Fintype.card X : ℝ) ^ α ∧
    ∀ a ∈ A, ∃ ψ : Amplitude W, IsUnitVector ψ ∧
      ∑ x, ‖∑ w, ψ w * U a w x‖ ≥ β * Real.sqrt (Fintype.card X)

/-- The integral of the absolute value of cosine over a full period from zero to `2 * π` equals
four [HallgrenHarrow2008]. -/
lemma integral_abs_cos_zero_two_pi :
    (∫ φ in (0:ℝ)..(2 * Real.pi), |Real.cos φ|) = 4 := by
  have hcont : Continuous (fun x : ℝ => |Real.cos x|) := by fun_prop
  have hper : Function.Periodic (fun x : ℝ => |Real.cos x|) Real.pi := by
    intro x
    change |Real.cos (x + Real.pi)| = |Real.cos x|
    rw [Real.cos_add_pi, abs_neg]
  have hsplit : (∫ φ in (0:ℝ)..(2 * Real.pi), |Real.cos φ|)
      = (∫ φ in (0:ℝ)..Real.pi, |Real.cos φ|)
        + ∫ φ in Real.pi..(2 * Real.pi), |Real.cos φ| := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hshift : (∫ φ in Real.pi..(2 * Real.pi), |Real.cos φ|)
      = ∫ φ in (0:ℝ)..Real.pi, |Real.cos φ| := by
    have h := hper.intervalIntegral_add_eq (t := Real.pi) (s := 0)
    simpa [two_mul, zero_add] using h
  have hshift2 : (∫ φ in (0:ℝ)..Real.pi, |Real.cos φ|)
      = ∫ φ in (-(Real.pi/2))..(Real.pi/2), |Real.cos φ| := by
    have h := hper.intervalIntegral_add_eq (t := 0) (s := -(Real.pi/2))
    simpa [zero_add, show -(Real.pi/2) + Real.pi = Real.pi/2 by ring] using h
  have hcos : (∫ φ in (-(Real.pi/2))..(Real.pi/2), |Real.cos φ|)
      = ∫ φ in (-(Real.pi/2))..(Real.pi/2), Real.cos φ := by
    apply intervalIntegral.integral_congr
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
    change |Real.cos φ| = Real.cos φ
    rw [abs_of_nonneg]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ.1 hφ.2
  rw [hsplit, hshift, hshift2, hcos, integral_cos]
  simp
  ring

/-- The integral over a full phase period of the absolute real part of a rotated complex number
`z` equals `4 * ‖z‖` [HallgrenHarrow2008]. -/
lemma integral_norm_re_exp (z : ℂ) :
    (∫ φ in (0:ℝ)..(2 * Real.pi), ‖(Complex.exp (-(φ:ℂ) * Complex.I) * z).re‖) = 4 * ‖z‖ := by
  have hpt : ∀ φ : ℝ,
      ‖(Complex.exp (-(φ:ℂ) * Complex.I) * z).re‖ = ‖z‖ * |Real.cos (φ - (z.arg:ℝ))| := by
    intro φ
    have hz : (‖z‖ : ℂ) * Complex.exp ((z.arg : ℝ) * Complex.I) = z :=
      Complex.norm_mul_exp_arg_mul_I z
    have hexp : Complex.exp (-(φ:ℂ) * Complex.I) * Complex.exp ((z.arg : ℝ) * Complex.I)
        = Complex.exp (((z.arg : ℝ) - φ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hval : Complex.exp (-(φ:ℂ) * Complex.I) * z
        = (‖z‖ : ℂ) * Complex.exp (((z.arg : ℝ) - φ) * Complex.I) := by
      conv_lhs => rw [← hz]
      rw [← mul_assoc, mul_comm (Complex.exp (-(φ:ℂ) * Complex.I)) (‖z‖ : ℂ), mul_assoc, hexp]
    have hre : (Complex.exp (-(φ:ℂ) * Complex.I) * z).re
        = ‖z‖ * Real.cos ((z.arg : ℝ) - φ) := by
      rw [hval, Complex.re_ofReal_mul, Complex.exp_re]
      simp
    rw [hre, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg z)]
    congr 2
    rw [show (z.arg : ℝ) - φ = -(φ - (z.arg : ℝ)) by ring, Real.cos_neg]
  have hcongr : (∫ φ in (0:ℝ)..(2 * Real.pi), ‖(Complex.exp (-(φ:ℂ) * Complex.I) * z).re‖)
      = ∫ φ in (0:ℝ)..(2 * Real.pi), ‖z‖ * |Real.cos (φ - (z.arg:ℝ))| := by
    apply intervalIntegral.integral_congr
    intro φ _
    exact hpt φ
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hsub : (∫ φ in (0:ℝ)..(2 * Real.pi), |Real.cos (φ - (z.arg:ℝ))|)
      = ∫ ψ in (0 - (z.arg:ℝ))..(2 * Real.pi - (z.arg:ℝ)), |Real.cos ψ| :=
    intervalIntegral.integral_comp_sub_right (fun ψ => |Real.cos ψ|) (z.arg : ℝ)
  rw [hsub]
  have hper : Function.Periodic (fun x : ℝ => |Real.cos x|) (2 * Real.pi) := by
    intro x
    change |Real.cos (x + 2 * Real.pi)| = |Real.cos x|
    rw [Real.cos_add_two_pi]
  have hperEq : (∫ ψ in (0 - (z.arg:ℝ))..(2 * Real.pi - (z.arg:ℝ)), |Real.cos ψ|)
      = ∫ ψ in (0:ℝ)..(2 * Real.pi), |Real.cos ψ| := by
    have h := hper.intervalIntegral_add_eq (t := 0 - (z.arg:ℝ)) (s := 0)
    simpa [zero_add, show -(z.arg:ℝ) + 2 * Real.pi = 2 * Real.pi - (z.arg:ℝ) by ring] using h
  rw [hperEq, integral_abs_cos_zero_two_pi]
  ring

/-- For any finite family of complex numbers, signs in `{1, -1}` can be chosen so that the norm
of their signed sum is at least `2 / π` times the sum of their norms [HallgrenHarrow2008]. -/
theorem lemma10_signs {X : Type} [Fintype X] (x : X → ℂ) :
    ∃ θ : X → ℤ, (∀ k, θ k = 1 ∨ θ k = -1) ∧
      (2 / Real.pi) * (∑ k, ‖x k‖) ≤ ‖∑ k, (θ k : ℂ) * x k‖ := by
  set F : ℝ → ℝ := fun φ => ∑ k : X, ‖(Complex.exp (-(φ:ℂ) * Complex.I) * x k).re‖
  have hcont : Continuous F := by
    unfold F; fun_prop
  have hInt : (∫ φ in (0:ℝ)..(2 * Real.pi), F φ) = 4 * (∑ k, ‖x k‖) := by
    unfold F
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [integral_norm_re_exp]
      rw [Finset.mul_sum]
    · intro k _
      exact (by fun_prop : Continuous (fun φ : ℝ =>
        ‖(Complex.exp (-(φ:ℂ) * Complex.I) * x k).re‖)).intervalIntegrable _ _
  have hvol_ne : volume (Set.Ioc (0:ℝ) (2 * Real.pi)) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos]))
  have hvol_top : volume (Set.Ioc (0:ℝ) (2 * Real.pi)) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hint : IntegrableOn F (Set.Ioc (0:ℝ) (2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1
      (hcont.intervalIntegrable _ _)
  obtain ⟨φ, _, hφle⟩ := exists_setAverage_le (μ := volume) (s := Set.Ioc (0:ℝ) (2 * Real.pi))
    hvol_ne hvol_top hint
  have hvol_real : (volume.real (Set.Ioc (0:ℝ) (2 * Real.pi))) = 2 * Real.pi := by
    rw [MeasureTheory.Measure.real_def, Real.volume_Ioc, sub_zero]
    rw [ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
  have hsa : (⨍ a in Set.Ioc (0:ℝ) (2 * Real.pi), F a ∂volume)
      = (2 / Real.pi) * (∑ k, ‖x k‖) := by
    rw [setAverage_eq, smul_eq_mul, hvol_real,
      ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2 * Real.pi by positivity), hInt]
    field_simp
    ring
  rw [hsa] at hφle
  refine ⟨fun k => if 0 ≤ (Complex.exp (-(φ:ℂ) * Complex.I) * x k).re then 1 else -1, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs <;> simp
  · set z : X → ℂ := fun k => Complex.exp (-(φ:ℂ) * Complex.I) * x k
    have hstep : F φ ≤ ‖∑ k, ((if 0 ≤ (z k).re then (1:ℤ) else -1) : ℂ) * z k‖ := by
      have hre : (∑ k, ((if 0 ≤ (z k).re then (1:ℤ) else -1) : ℂ) * z k).re = F φ := by
        unfold F z
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : 0 ≤ (Complex.exp (-(φ:ℂ) * Complex.I) * x k).re
        · rw [ite_eq_left h]
          push_cast
          rw [one_mul, Real.norm_eq_abs, abs_of_nonneg h]
        · rw [ite_eq_right h]
          have hneg : (Complex.exp (-(φ:ℂ) * Complex.I) * x k).re < 0 := lt_of_not_ge h
          rw [neg_one_mul, Complex.neg_re, Real.norm_eq_abs, abs_of_neg hneg]
      calc F φ = |(∑ k, ((if 0 ≤ (z k).re then (1:ℤ) else -1) : ℂ) * z k).re| := by
              rw [hre, abs_of_nonneg]
              unfold F
              positivity
        _ ≤ ‖∑ k, ((if 0 ≤ (z k).re then (1:ℤ) else -1) : ℂ) * z k‖ :=
              Complex.abs_re_le_norm _
    have heq : (∑ k, ((if 0 ≤ (z k).re then (1:ℤ) else -1) : ℂ) * z k)
        = Complex.exp (-(φ:ℂ) * Complex.I)
          * ∑ k, ((if 0 ≤ (z k).re then (1:ℤ) else -1) : ℂ) * x k := by
      unfold z
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [heq, norm_mul] at hstep
    have hnorm : ‖Complex.exp (-(φ:ℂ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [hnorm, one_mul] at hstep
    exact le_trans hφle (by simpa [z] using hstep)

/-- For a pseudo-dispersing array with nonnegative `β` and nonempty input type, at least `card X
^ α` labels possess signs and a unit auxiliary vector with squared normalized overlap at
least `(2 / π * β) ^ 2` [HallgrenHarrow2008]. -/
theorem theorem9_quantum_part
    {M W X : Type} [Fintype M] [Fintype W] [Fintype X] [DecidableEq M] [Nonempty X]
    (U : M → W → X → ℂ) {α β : ℝ} (hβ : 0 ≤ β)
    (hpd : IsPseudoDispersing U α β) :
    ∃ A : Finset M, (A.card : ℝ) ≥ (Fintype.card X : ℝ) ^ α ∧
      ∀ a ∈ A, ∃ θ : X → ℤ, (∀ x, θ x = 1 ∨ θ x = -1) ∧
        ∃ ψ : Amplitude W, IsUnitVector ψ ∧
          (2 / Real.pi * β) ^ 2 ≤
            ‖(1 / (Real.sqrt (Fintype.card X) : ℂ)) *
              ∑ x, (θ x : ℂ) * ∑ w, ψ w * U a w x‖ ^ 2 := by
  obtain ⟨A, hA, hforall⟩ := hpd
  refine ⟨A, hA, ?_⟩
  intro a ha
  obtain ⟨ψ, hψ, hsum⟩ := hforall a ha
  set z : X → ℂ := fun x => ∑ w, ψ w * U a w x with hz
  obtain ⟨θ, hθsign, hθ⟩ := lemma10_signs z
  refine ⟨θ, hθsign, ψ, hψ, ?_⟩
  have hNpos_nat : 0 < Fintype.card X := Fintype.card_pos_iff.mpr inferInstance
  have hNpos : (0:ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast hNpos_nat
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card X) := Real.sqrt_pos.mpr hNpos
  have hsum' : β * Real.sqrt (Fintype.card X) ≤ ∑ x, ‖z x‖ := by
    simpa [z] using hsum
  have hθ' : (2 / Real.pi) * (∑ x, ‖z x‖) ≤ ‖∑ x, (θ x : ℂ) * z x‖ := hθ
  have hπ : 0 ≤ 2 / Real.pi := by positivity
  have hstep : (2 / Real.pi * β) * Real.sqrt (Fintype.card X)
      ≤ ‖∑ x, (θ x : ℂ) * z x‖ := by
    calc (2 / Real.pi * β) * Real.sqrt (Fintype.card X)
        = (2 / Real.pi) * (β * Real.sqrt (Fintype.card X)) := by ring
      _ ≤ (2 / Real.pi) * (∑ x, ‖z x‖) := by gcongr
      _ ≤ ‖∑ x, (θ x : ℂ) * z x‖ := hθ'
  have hnormc : ‖(1 / (Real.sqrt (Fintype.card X) : ℂ))‖ = 1 / Real.sqrt (Fintype.card X) := by
    rw [norm_div, norm_one]
    congr 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos]
  have hlow : 2 / Real.pi * β
      ≤ ‖(1 / (Real.sqrt (Fintype.card X) : ℂ)) * ∑ x, (θ x : ℂ) * z x‖ := by
    have h1 : (0:ℝ) ≤ 1 / Real.sqrt (Fintype.card X) :=
      le_of_lt (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hstep h1
    have heq : (1 / Real.sqrt (Fintype.card X)) *
        ((2 / Real.pi * β) * Real.sqrt (Fintype.card X)) = 2 / Real.pi * β := by
      field_simp
    rw [heq] at hmul
    rw [norm_mul, hnormc]
    exact hmul
  have hsq : (2 / Real.pi * β) ^ 2
      ≤ ‖(1 / (Real.sqrt (Fintype.card X) : ℂ)) * ∑ x, (θ x : ℂ) * z x‖ ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) hlow
  simpa [z] using hsq

/-- A transcript map with `q` Boolean entries and an output map that optionally guesses the
secret index. -/
structure ClassicalQueryAlgorithm (A : Type) (q : ℕ) where
  transcript : A → (Fin q → Bool)
  output : (Fin q → Bool) → Option A

/-- The finite set of secret indices correctly recovered from their transcripts by the
algorithm. -/
noncomputable def ClassicalQueryAlgorithm.successSet {A : Type} {q : ℕ}
    [Fintype A] [DecidableEq A] (alg : ClassicalQueryAlgorithm A q) : Finset A :=
  Finset.univ.filter (fun a => alg.output (alg.transcript a) = some a)

/-- An algorithm with `q` Boolean transcript entries correctly recovers at most `2 ^ q` secret
indices. -/
theorem successSet_card_le {A : Type} [Fintype A] [DecidableEq A] {q : ℕ}
    (alg : ClassicalQueryAlgorithm A q) : alg.successSet.card ≤ 2 ^ q := by
  classical
  have hmaps : Set.MapsTo alg.transcript ↑alg.successSet
      ↑(Finset.univ : Finset (Fin q → Bool)) := fun a _ => Finset.mem_univ _
  have hinj : Set.InjOn alg.transcript ↑alg.successSet := by
    intro a ha b hb hab
    have ha' : alg.output (alg.transcript a) = some a := by
      have hmem : a ∈ alg.successSet := ha
      simp only [ClassicalQueryAlgorithm.successSet, Finset.mem_filter] at hmem
      exact hmem.2
    have hb' : alg.output (alg.transcript b) = some b := by
      have hmem : b ∈ alg.successSet := hb
      simp only [ClassicalQueryAlgorithm.successSet, Finset.mem_filter] at hmem
      exact hmem.2
    have hab' : a = b := by
      apply Option.some.inj
      rw [← ha', hab, hb']
    exact hab'
  have hcard := Finset.card_le_card_of_injOn alg.transcript hmaps hinj
  have huniv : (Finset.univ : Finset (Fin q → Bool)).card = 2 ^ q := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  simpa [huniv] using hcard

/-- If the secret space has size at least `2 ^ (α * n)`, the uniform success fraction of a
`q`-bit transcript algorithm is at most `2 ^ (q - α * n)` [HallgrenHarrow2008]. -/
theorem theorem9_classical_average
    {A : Type} [Fintype A] [DecidableEq A] {n q : ℕ} {α : ℝ}
    (hA : (2:ℝ) ^ (α * (n:ℝ)) ≤ (Fintype.card A : ℝ))
    (alg : ClassicalQueryAlgorithm A q) :
    (alg.successSet.card : ℝ) / (Fintype.card A : ℝ)
      ≤ (2:ℝ) ^ ((q:ℝ) - α * (n:ℝ)) := by
  have hpow2_pos : (0:ℝ) < (2:ℝ) ^ (α * (n:ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hApos : (0:ℝ) < (Fintype.card A : ℝ) := lt_of_lt_of_le hpow2_pos hA
  have hcle : (alg.successSet.card : ℝ) ≤ (2:ℝ) ^ (q:ℝ) := by
    have h1 : alg.successSet.card ≤ 2 ^ q := successSet_card_le alg
    have h2 : (alg.successSet.card : ℝ) ≤ ((2:ℝ) ^ q) := by exact_mod_cast h1
    rwa [← Real.rpow_natCast] at h2
  have h2q_pos : (0:ℝ) < (2:ℝ) ^ (q:ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul : (alg.successSet.card : ℝ) * (2:ℝ) ^ (α * (n:ℝ))
      ≤ (2:ℝ) ^ (q:ℝ) * (Fintype.card A : ℝ) := by
    have h := mul_le_mul hcle hA (le_of_lt hpow2_pos) (le_of_lt h2q_pos)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  rw [div_le_iff₀ hApos]
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
  rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ hpow2_pos]
  exact hmul

/-- If the secret space has size at least `2 ^ (α * n)` and the uniform success fraction is at
least positive `δ`, then `q ≥ α * n + logb 2 δ` [HallgrenHarrow2008]. -/
theorem theorem9_classical_lower_bound
    {A : Type} [Fintype A] [DecidableEq A] {n q : ℕ} {α δ : ℝ}
    (hA : (2:ℝ) ^ (α * (n:ℝ)) ≤ (Fintype.card A : ℝ))
    (hδ : 0 < δ)
    (alg : ClassicalQueryAlgorithm A q)
    (hsucc : δ ≤ (alg.successSet.card : ℝ) / (Fintype.card A : ℝ)) :
    α * (n:ℝ) + Real.logb 2 δ ≤ (q:ℝ) := by
  have h1 := theorem9_classical_average hA alg
  have h2 : δ ≤ (2:ℝ) ^ ((q:ℝ) - α * (n:ℝ)) := le_trans hsucc h1
  have hexp_pos : (0:ℝ) < (2:ℝ) ^ ((q:ℝ) - α * (n:ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hlog := Real.logb_le_logb_of_le (b := (2:ℝ)) (by norm_num) hδ h2
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  linarith

/-- The recurrence with initial value zero and step `findQueryCount m (j + 1) = m *
(findQueryCount m j + 1)`. -/
def findQueryCount (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => m * (findQueryCount m j + 1)

/-- Multiplying `findQueryCount m j` by `m - 1` over the reals gives `m ^ (j + 1) - m`. -/
lemma findQueryCount_closed (m j : ℕ) :
    ((m:ℝ) - 1) * (findQueryCount m j : ℝ) = (m:ℝ)^(j+1) - (m:ℝ) := by
  induction j with
  | zero => simp [findQueryCount]
  | succ j ih =>
      rw [findQueryCount]
      push_cast
      have hp : (m:ℝ)^(j+1+1) = (m:ℝ)^(j+1) * (m:ℝ) := by rw [pow_succ]
      nlinarith [ih, hp]

/-- For `m ≥ 2`, the recurrence `findQueryCount m j` is at most `m ^ (j + 1)`. -/
lemma findQueryCount_le_pow (m j : ℕ) (hm : 2 ≤ m) :
    findQueryCount m j ≤ m ^ (j + 1) := by
  have hclosed := findQueryCount_closed m j
  have hm2 : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hq_nonneg : (0:ℝ) ≤ (findQueryCount m j : ℝ) := by positivity
  have hm1 : (1:ℝ) ≤ (m:ℝ) - 1 := by linarith
  have hle1 : (findQueryCount m j : ℝ) ≤ ((m:ℝ)-1) * (findQueryCount m j : ℝ) := by
    nlinarith [hm1, hq_nonneg]
  have hle2 : ((m:ℝ)-1) * (findQueryCount m j : ℝ) ≤ (m:ℝ)^(j+1) := by
    rw [hclosed]
    have hpow : (0:ℝ) ≤ (m:ℝ)^(j+1) := pow_nonneg (by linarith) _
    linarith
  have hcast : (findQueryCount m j : ℝ) ≤ (m:ℝ)^(j+1) := le_trans hle1 hle2
  exact_mod_cast hcast

/-- Every natural number `c` is at most `2 ^ c`. -/
private lemma nat_le_two_pow (c : ℕ) : c ≤ 2 ^ c := by
  induction c with
  | zero => decide
  | succ d ih =>
      calc d + 1 ≤ 2 ^ d + 2 ^ d := by
            have h2 : 0 < 2 ^ d := pow_pos (by norm_num) d
            omega
        _ = 2 ^ (d + 1) := by rw [pow_succ]; ring

/-- If `2 ≤ c ≤ n` and `2 ^ k ≤ n`, then `findQueryCount c k ≤ n ^ (c + 1)`
[HallgrenHarrow2008]. -/
theorem findQueryCount_polynomial (c k n : ℕ) (hc : 2 ≤ c)
    (hn : c ≤ n) (hk : 2 ^ k ≤ n) :
    findQueryCount c k ≤ n ^ (c + 1) := by
  have hcle : c ≤ 2 ^ c := nat_le_two_pow c
  calc findQueryCount c k ≤ c ^ (k + 1) := findQueryCount_le_pow c k hc
    _ = c * c ^ k := by rw [pow_succ, mul_comm]
    _ ≤ c * (2 ^ c) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hcle k)
    _ = c * 2 ^ (c * k) := by rw [← pow_mul]
    _ = c * (2 ^ k) ^ c := by rw [mul_comm c k, pow_mul]
    _ ≤ c * n ^ c := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hk c)
    _ ≤ n * n ^ c := Nat.mul_le_mul_right (n ^ c) hn
    _ = n ^ (c + 1) := by rw [pow_succ, mul_comm]

/-- For `0 < δ ≤ 1`, taking at least `(4 / δ) * log (8 / δ)` repetitions bounds `(1 - δ / 2) ^
m` by `(δ / 8) ^ 2` [HallgrenHarrow2008]. -/
theorem repetition_failure_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ)
    (hm : (4 / δ) * Real.log (8 / δ) ≤ (m:ℝ)) :
    (1 - δ / 2) ^ m ≤ (δ / 8) ^ 2 := by
  have hdel : (0:ℝ) < δ / 2 := by linarith
  have h1 : 1 - δ / 2 ≤ Real.exp (-(δ / 2)) := by
    have := Real.add_one_le_exp (-(δ / 2))
    linarith
  have h2 : (1 - δ / 2) ^ m ≤ (Real.exp (-(δ / 2))) ^ m :=
    pow_le_pow_left₀ (by linarith) h1 m
  have h3 : (Real.exp (-(δ / 2))) ^ m = Real.exp (-(δ / 2) * m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hmul : 2 * Real.log (8 / δ) ≤ (δ / 2) * (m:ℝ) := by
    have h4 : (δ / 2) * ((4 / δ) * Real.log (8 / δ)) = 2 * Real.log (8 / δ) := by
      field_simp
      ring
    calc 2 * Real.log (8 / δ) = (δ / 2) * ((4 / δ) * Real.log (8 / δ)) := h4.symm
      _ ≤ (δ / 2) * (m:ℝ) := mul_le_mul_of_nonneg_left hm hdel.le
  have h5 : Real.exp (-(δ / 2) * (m:ℝ)) ≤ Real.exp (-(2 * Real.log (8 / δ))) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h6 : Real.exp (-(2 * Real.log (8 / δ))) = (δ / 8) ^ 2 := by
    have hlog : Real.log (8 / δ) = -Real.log (δ / 8) := by
      rw [show (8:ℝ) / δ = (δ / 8)⁻¹ by field_simp]
      rw [Real.log_inv]
    rw [hlog]
    have hexp : (-(2 * (-Real.log (δ / 8))) : ℝ) = (2:ℕ) * Real.log (δ / 8) := by
      push_cast
      ring
    rw [hexp, Real.exp_nat_mul, Real.exp_log (by positivity)]
  calc (1 - δ / 2) ^ m ≤ (Real.exp (-(δ / 2))) ^ m := h2
    _ = Real.exp (-(δ / 2) * m) := h3
    _ ≤ Real.exp (-(2 * Real.log (8 / δ))) := h5
    _ = (δ / 8) ^ 2 := h6

/-- For fixed `c ≥ 2` and `0 < δ ≤ 1`, the query recurrence has the stated polynomial bound, the
target success expression is at least `2 / 3`, and the logarithmic repetition threshold
gives the stated failure bound [HallgrenHarrow2008]. -/
theorem theorem4_find_polynomial_time
    (c : ℕ) (hc : 2 ≤ c) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ n k : ℕ, c ≤ n → 2 ^ k ≤ n → findQueryCount c k ≤ n ^ (c + 1)) ∧
    (2 / 3 ≤ 1 - (δ / 8) ^ 2) ∧
    (∀ m : ℕ, (4 / δ) * Real.log (8 / δ) ≤ (m:ℝ) →
      (1 - δ / 2) ^ m ≤ (δ / 8) ^ 2) := by
  refine ⟨fun n k hn hk => findQueryCount_polynomial c k n hc hn hk, ?_,
    fun m hm => repetition_failure_bound hδ0 hδ1 m hm⟩
  have hle : δ / 8 ≤ 1 / 8 := by linarith
  have h8nn : (0:ℝ) ≤ δ / 8 := by linarith
  have hsq : (δ / 8) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ h8nn hle 2
  have hsmall : (1 / 8 : ℝ) ^ 2 = 1 / 64 := by norm_num
  rw [hsmall] at hsq
  linarith

/-- The finite fibre of the map `φ` over `y`. -/
def fibre {A σ : Type} [Fintype A] [DecidableEq σ] (φ : A → σ) (y : σ) : Finset A :=
  Finset.univ.filter (fun a => φ a = y)

/-- For nonnegative `B`, the number of elements lying in fibres of size at most `B` is at most
`card σ * B` [HallgrenHarrow2008]. -/
theorem card_bad_fibres_le {A σ : Type} [Fintype A] [Fintype σ] [DecidableEq σ]
    [DecidableEq A] (φ : A → σ) {B : ℝ} (hB : 0 ≤ B) :
    ((Finset.univ.filter (fun a => ((fibre φ (φ a)).card : ℝ) ≤ B)).card : ℝ)
      ≤ (Fintype.card σ : ℝ) * B := by
  classical
  set s : Finset σ := Finset.univ.filter (fun y => ((fibre φ y).card : ℝ) ≤ B) with hs
  have hsub : Finset.univ.filter (fun a => ((fibre φ (φ a)).card : ℝ) ≤ B)
      ⊆ s.biUnion (fun y => fibre φ y) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Finset.mem_biUnion.mpr ⟨φ a, by simp [hs, ha], by simp [fibre]⟩
  have hc := Finset.card_le_card hsub
  have h2 : (s.biUnion (fun y => fibre φ y)).card ≤ ∑ y ∈ s, (fibre φ y).card :=
    Finset.card_biUnion_le
  have h3 : ((∑ y ∈ s, (fibre φ y).card : ℕ) : ℝ) ≤ ∑ _y ∈ s, B := by
    push_cast
    apply Finset.sum_le_sum
    intro y hy
    have hy' : y ∈ s := hy
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hy'
    exact hy'
  have h4 : (∑ _y ∈ s, B) = (s.card : ℝ) * B := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have h5 : (s.card : ℝ) ≤ (Fintype.card σ : ℝ) := by
    have hle : s.card ≤ (Finset.univ : Finset σ).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    simpa using hle
  calc ((Finset.univ.filter (fun a => ((fibre φ (φ a)).card : ℝ) ≤ B)).card : ℝ)
      ≤ ((s.biUnion (fun y => fibre φ y)).card : ℝ) := by exact_mod_cast hc
    _ ≤ ((∑ y ∈ s, (fibre φ y).card : ℕ) : ℝ) := by exact_mod_cast h2
    _ ≤ ∑ _y ∈ s, B := h3
    _ = (s.card : ℝ) * B := h4
    _ ≤ (Fintype.card σ : ℝ) * B := mul_le_mul_of_nonneg_right h5 hB

/-- For `M = card A > 1` and `Q < M ^ (1 / 3)`, at most an `M ^ (-1 / 3)` fraction of elements
lie in fibres of size at most `M ^ (2 / 3) / 2 ^ k`. Fibres of size at least `M ^ (1 / 3)`
also satisfy the stated reciprocal remaining-size bound [HallgrenHarrow2008]. -/
theorem internal_node_hit_probability
    {A : Type} [Fintype A] [DecidableEq A] (k Q : ℕ) (φ : A → (Fin k → Bool))
    (hM : 1 < Fintype.card A)
    (hQ : (Q:ℝ) < (Fintype.card A : ℝ) ^ (1/3:ℝ)) :
    ((Finset.univ.filter (fun a =>
        ((fibre φ (φ a)).card : ℝ)
          ≤ (Fintype.card A : ℝ) ^ (2/3:ℝ) / (2:ℝ) ^ k)).card : ℝ)
        / (Fintype.card A : ℝ) ≤ (Fintype.card A : ℝ) ^ (-(1/3:ℝ)) ∧
    (∀ a : A, (Fintype.card A : ℝ) ^ (1/3:ℝ) ≤ ((fibre φ (φ a)).card : ℝ) →
      (1:ℝ) / (((fibre φ (φ a)).card : ℝ) - (Q:ℝ))
        ≤ 1 / ((Fintype.card A : ℝ) ^ (1/3:ℝ) - (Q:ℝ))) := by
  have hMpos : (0:ℝ) < (Fintype.card A : ℝ) := by
    exact_mod_cast (lt_trans Nat.zero_lt_one hM)
  have hBpos : (0:ℝ) < (Fintype.card A : ℝ) ^ (2/3:ℝ) := Real.rpow_pos_of_pos hMpos _
  have h2kpos : (0:ℝ) < (2:ℝ) ^ k := by positivity
  constructor
  · have hB : (0:ℝ) ≤ (Fintype.card A : ℝ) ^ (2/3:ℝ) / (2:ℝ) ^ k :=
      le_of_lt (div_pos hBpos h2kpos)
    have hbound := card_bad_fibres_le φ (B := (Fintype.card A : ℝ) ^ (2/3:ℝ) / (2:ℝ) ^ k) hB
    have hcardσ : (Fintype.card (Fin k → Bool) : ℝ) = (2:ℝ) ^ k := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      push_cast
      ring
    rw [hcardσ] at hbound
    have h2kne : (2:ℝ) ^ k ≠ 0 := ne_of_gt h2kpos
    have hbad : ((Finset.univ.filter (fun a =>
        ((fibre φ (φ a)).card : ℝ)
          ≤ (Fintype.card A : ℝ) ^ (2/3:ℝ) / (2:ℝ) ^ k)).card : ℝ)
        ≤ (Fintype.card A : ℝ) ^ (2/3:ℝ) := by
      calc ((Finset.univ.filter (fun a =>
            ((fibre φ (φ a)).card : ℝ)
              ≤ (Fintype.card A : ℝ) ^ (2/3:ℝ) / (2:ℝ) ^ k)).card : ℝ)
          ≤ (2:ℝ) ^ k * ((Fintype.card A : ℝ) ^ (2/3:ℝ) / (2:ℝ) ^ k) := hbound
        _ = (Fintype.card A : ℝ) ^ (2/3:ℝ) := by field_simp
    have hstep : (Fintype.card A : ℝ) ^ (2/3:ℝ) / (Fintype.card A : ℝ)
        = (Fintype.card A : ℝ) ^ (-(1/3:ℝ)) := by
      nth_rewrite 2 [show (Fintype.card A : ℝ) = (Fintype.card A : ℝ) ^ (1:ℝ) from
        (Real.rpow_one _).symm]
      rw [← Real.rpow_sub hMpos]
      rw [show (2/3:ℝ) - 1 = -(1/3) by norm_num]
    have heq : (Fintype.card A : ℝ) ^ (2/3:ℝ)
        = (Fintype.card A : ℝ) ^ (-(1/3:ℝ)) * (Fintype.card A : ℝ) := by
      rw [← hstep]
      field_simp
    rw [div_le_iff₀ hMpos]
    exact le_trans hbad heq.le
  · intro a ha
    have hcube_pos : (0:ℝ) < (Fintype.card A : ℝ) ^ (1/3:ℝ) := Real.rpow_pos_of_pos hMpos _
    have hden : (0:ℝ) < (Fintype.card A : ℝ) ^ (1/3:ℝ) - (Q:ℝ) := by linarith
    have hle : (Fintype.card A : ℝ) ^ (1/3:ℝ) - (Q:ℝ)
        ≤ ((fibre φ (φ a)).card : ℝ) - (Q:ℝ) := by linarith
    exact one_div_le_one_div_of_le hden hle

/-- The base-two logarithm of `2 ^ (α * n)` equals `α * n` [HallgrenHarrow2008]. -/
lemma logb_two_rpow (α : ℝ) (n : ℕ) :
    Real.logb 2 ((2:ℝ) ^ (α * (n:ℝ))) = α * (n:ℝ) := by
  rw [Real.logb_rpow (by norm_num) (by norm_num)]

/-- If both correction terms in the assumed maximum bound for `p` are at most `n ^ (-c * logb 2
n)`, then `p` is at most one half plus that expression [HallgrenHarrow2008]. -/
theorem theorem6_classical_superpolynomial_bound
    (n Q ℓ : ℕ) {M : ℝ} (_hM : 1 < M) {c : ℝ} (_hc : 0 < c)
    (p : ℝ)
    (hbound : p ≤ 1 / 2 + max ((Q:ℝ) / (M ^ (1/3:ℝ) - (Q:ℝ)))
        ((Q:ℝ) * (Real.logb 2 M / 3) ^ (-(ℓ:ℤ))))
    (hterm₁ : (Q:ℝ) / (M ^ (1/3:ℝ) - (Q:ℝ))
        ≤ (n:ℝ) ^ (-(c * Real.logb 2 (n:ℝ))))
    (hterm₂ : (Q:ℝ) * (Real.logb 2 M / 3) ^ (-(ℓ:ℤ))
        ≤ (n:ℝ) ^ (-(c * Real.logb 2 (n:ℝ)))) :
    p ≤ 1 / 2 + (n:ℝ) ^ (-(c * Real.logb 2 (n:ℝ))) := by
  have hmax : max ((Q:ℝ) / (M ^ (1/3:ℝ) - (Q:ℝ)))
      ((Q:ℝ) * (Real.logb 2 M / 3) ^ (-(ℓ:ℤ)))
      ≤ (n:ℝ) ^ (-(c * Real.logb 2 (n:ℝ))) := max_le hterm₁ hterm₂
  linarith

/-- Finite group Fourier data consisting of positive representation dimensions whose squares sum
to the group order, together with a complex array indexed by the corresponding matrix
coordinates. -/
structure GroupFourierData (G : Type) [Group G] [Fintype G]
    (Irr : Type) [Fintype Irr] where
  d : Irr → ℕ
  d_pos : ∀ lam, 0 < d lam
  sum_sq : ∑ lam, d lam ^ 2 = Fintype.card G
  U : (Σ lam : Irr, Fin (d lam) × Fin (d lam)) → G → ℂ

/-- For a group of order greater than one, the logarithm of the sum of the dimensions in
`GroupFourierData`, divided by the logarithm of the group order, is at least one half
[HallgrenHarrow2008]. -/
lemma group_fourier_alpha_ge_half
    {G : Type} [Group G] [Fintype G] {Irr : Type} [Fintype Irr]
    (D : GroupFourierData G Irr) (hG : 1 < Fintype.card G) :
    (1 / 2 : ℝ) ≤ Real.log (∑ lam, (D.d lam : ℝ)) / Real.log (Fintype.card G) := by
  have hd_nonneg : ∀ lam, (0:ℝ) ≤ (D.d lam : ℝ) := fun lam => by positivity
  have hS_nonneg : (0:ℝ) ≤ ∑ lam, (D.d lam : ℝ) :=
    Finset.sum_nonneg (fun lam _ => hd_nonneg lam)

  have hsquare : (∑ lam, (D.d lam : ℝ))^2 = ∑ i, ∑ j, (D.d i : ℝ) * (D.d j : ℝ) := by
    rw [sq, Finset.sum_mul_sum]

  have hdiag_le : ∑ lam, (D.d lam : ℝ)^2 ≤ (∑ lam, (D.d lam : ℝ))^2 := by
    rw [hsquare]
    apply Finset.sum_le_sum
    intro i _
    have hsingle : (D.d i : ℝ) ≤ ∑ j, (D.d j : ℝ) :=
      Finset.single_le_sum (fun j _ => hd_nonneg j) (Finset.mem_univ i)
    calc (D.d i : ℝ)^2 = (D.d i : ℝ) * (D.d i : ℝ) := by ring
      _ ≤ (D.d i : ℝ) * ∑ j, (D.d j : ℝ) :=
          mul_le_mul_of_nonneg_left hsingle (hd_nonneg i)
      _ = ∑ j, (D.d i : ℝ) * (D.d j : ℝ) := by rw [Finset.mul_sum]

  have hsumsq : (∑ lam, (D.d lam : ℝ)^2) = (Fintype.card G : ℝ) := by
    rw [← D.sum_sq]
    push_cast
    ring

  have hcard_le : (Fintype.card G : ℝ) ≤ (∑ lam, (D.d lam : ℝ))^2 := by
    rw [← hsumsq]
    exact hdiag_le
  have hsqrt_le : Real.sqrt (Fintype.card G : ℝ) ≤ ∑ lam, (D.d lam : ℝ) := by
    calc Real.sqrt (Fintype.card G : ℝ) ≤ Real.sqrt ((∑ lam, (D.d lam : ℝ))^2) :=
          Real.sqrt_le_sqrt hcard_le
      _ = ∑ lam, (D.d lam : ℝ) := Real.sqrt_sq hS_nonneg
  have hcard_pos : (0:ℝ) < (Fintype.card G : ℝ) := by
    have h : 0 < Fintype.card G := lt_trans Nat.zero_lt_one hG
    exact_mod_cast h
  have hlog_le : Real.log (Real.sqrt (Fintype.card G : ℝ)) ≤
      Real.log (∑ lam, (D.d lam : ℝ)) :=
    Real.log_le_log (Real.sqrt_pos.mpr hcard_pos) hsqrt_le
  rw [Real.log_sqrt (le_of_lt hcard_pos)] at hlog_le
  have hGlog_pos : 0 < Real.log (Fintype.card G : ℝ) :=
    Real.log_pos (by exact_mod_cast hG)
  rw [le_div_iff₀ hGlog_pos]
  have hhalf : (1/2 : ℝ) * Real.log (Fintype.card G : ℝ) =
      Real.log (Fintype.card G : ℝ) / 2 := by ring
  rw [hhalf]
  exact hlog_le

/-- The number of matrix-coordinate row indices in `GroupFourierData` equals the group order
[HallgrenHarrow2008]. -/
theorem group_fourier_row_card
    {G : Type} [Group G] [Fintype G] {Irr : Type} [Fintype Irr]
    (D : GroupFourierData G Irr) :
    Fintype.card (Σ lam : Irr, Fin (D.d lam) × Fin (D.d lam)) = Fintype.card G := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hsq : ∀ lam, D.d lam * D.d lam = D.d lam ^ 2 := fun lam => by ring
  simp only [hsq]
  exact D.sum_sq

/-- If the Fourier data satisfy the stated row-norm lower bound and the logarithmic dimension
ratio is at most one, their array with a trivial auxiliary index is pseudo-dispersing with
that ratio and `β = 1 / sqrt 2` [HallgrenHarrow2008]. -/
theorem theorem11_fourier_pseudo_dispersing
    {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {Irr : Type} [Fintype Irr] [DecidableEq Irr]
    (D : GroupFourierData G Irr) (hG : 1 < Fintype.card G)
    (hα1 : Real.log (∑ lam, (D.d lam : ℝ)) / Real.log (Fintype.card G) ≤ 1)
    (hrow : ∀ a : (Σ lam : Irr, Fin (D.d lam) × Fin (D.d lam)),
      (1 / Real.sqrt 2) * Real.sqrt (Fintype.card G) ≤ ∑ g, ‖D.U a g‖) :
    IsPseudoDispersing
      (fun (a : Σ lam : Irr, Fin (D.d lam) × Fin (D.d lam)) (_ : PUnit) (g : G) => D.U a g)
      (Real.log (∑ lam, (D.d lam : ℝ)) / Real.log (Fintype.card G)) (1 / Real.sqrt 2) := by
  refine ⟨Finset.univ, ?_, ?_⟩
  · have hα0 : (0:ℝ) ≤ Real.log (∑ lam, (D.d lam : ℝ)) / Real.log (Fintype.card G) :=
      le_trans (by norm_num) (group_fourier_alpha_ge_half D hG)
    have hcard : (Finset.univ :
        Finset (Σ lam : Irr, Fin (D.d lam) × Fin (D.d lam))).card = Fintype.card G := by
      rw [Finset.card_univ, group_fourier_row_card D]
    rw [hcard]
    have hG1 : (1:ℝ) ≤ (Fintype.card G : ℝ) := by
      exact_mod_cast (le_of_lt hG)
    exact Real.rpow_le_self_of_one_le hG1 hα1
  · intro a _
    refine ⟨fun _ => 1, ?_, ?_⟩
    · simp [IsUnitVector]
    · simpa using hrow a

/-- The cyclic Fourier matrix on `ZMod N`, with phase `exp (2 * π * I * (a * x).val / N)` and
normalization `1 / sqrt N`. -/
noncomputable def cyclicQFT (N : ℕ) [NeZero N] (a x : ZMod N) : ℂ :=
  (1 / (Real.sqrt N : ℂ)) *
    Complex.exp (((2 * Real.pi * ((a * x).val : ℝ) / N : ℝ)) * Complex.I)

/-- For nonzero `N`, each row of `cyclicQFT N` has sum of entry norms equal to `sqrt N`
[HallgrenHarrow2008]. -/
theorem cyclicQFT_row_norm (N : ℕ) [NeZero N] (a : ZMod N) :
    ∑ x : ZMod N, ‖cyclicQFT N a x‖ = Real.sqrt N := by
  have hNpos : (0:ℝ) < (N:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsqrt_pos : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr hNpos
  have hpt : ∀ x : ZMod N, ‖cyclicQFT N a x‖ = 1 / Real.sqrt N := by
    intro x
    unfold cyclicQFT
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hsqrt_pos]
  rw [Finset.sum_congr rfl (fun x _ => hpt x)]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [nsmul_eq_mul, mul_one_div, div_eq_iff (ne_of_gt hsqrt_pos)]
  nlinarith [Real.sq_sqrt hNpos.le]

/-- For `N > 1` and `0 ≤ α ≤ 1`, the cyclic Fourier matrix is dispersing with parameters `α` and
one [HallgrenHarrow2008]. -/
theorem cyclicQFT_dispersing (N : ℕ) [NeZero N] {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hN : 1 < N) :
    IsDispersing (cyclicQFT N) α 1 := by
  refine ⟨Finset.univ, ?_, ?_⟩
  · have hcard : ((Finset.univ : Finset (ZMod N)).card : ℝ) = (N:ℝ) := by
      rw [Finset.card_univ, ZMod.card]
    have hXcard : (Fintype.card (ZMod N) : ℝ) = (N:ℝ) := by
      rw [ZMod.card]
    rw [hcard, hXcard]
    have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (le_of_lt hN)
    exact Real.rpow_le_self_of_one_le hN1 hα1
  · intro a _
    rw [cyclicQFT_row_norm]
    simp

/-- For a finite nonnegative vector, the cube of its second moment is at most the square of its
first moment times its fourth moment [HallgrenHarrow2008]. -/
theorem l1_ge_fourth_moment {X : Type} [Fintype X] (y : X → ℝ) (hy : ∀ x, 0 ≤ y x) :
    (∑ x, y x ^ 2) ^ 3 ≤ (∑ x, y x) ^ 2 * (∑ x, y x ^ 4) := by
  set A : ℝ := ∑ x, y x ^ 2 with hAdef
  set B : ℝ := ∑ x, y x with hBdef
  set C : ℝ := ∑ x, y x ^ 3 with hCdef
  set D : ℝ := ∑ x, y x ^ 4 with hDdef
  have hAnn : 0 ≤ A := Finset.sum_nonneg (fun x _ => pow_nonneg (hy x) 2)
  have hBnn : 0 ≤ B := Finset.sum_nonneg (fun x _ => hy x)
  have hCnn : 0 ≤ C := Finset.sum_nonneg (fun x _ => pow_nonneg (hy x) 3)
  have hDnn : 0 ≤ D := Finset.sum_nonneg (fun x _ => pow_nonneg (hy x) 4)

  have h1 : A ^ 2 ≤ B * C := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun x => Real.sqrt (y x)) (g := fun x => y x * Real.sqrt (y x))

    have hfg : ∀ x, Real.sqrt (y x) * (y x * Real.sqrt (y x)) = y x ^ 2 := by
      intro x
      have hsq : Real.sqrt (y x) * Real.sqrt (y x) = y x := Real.mul_self_sqrt (hy x)
      calc Real.sqrt (y x) * (y x * Real.sqrt (y x))
          = y x * (Real.sqrt (y x) * Real.sqrt (y x)) := by ring
        _ = y x * y x := by rw [hsq]
        _ = y x ^ 2 := by ring
    have hf2 : ∀ x, (Real.sqrt (y x)) ^ 2 = y x := fun x => Real.sq_sqrt (hy x)
    have hg2 : ∀ x, (y x * Real.sqrt (y x)) ^ 2 = y x ^ 3 := by
      intro x
      have hsq : Real.sqrt (y x) * Real.sqrt (y x) = y x := Real.mul_self_sqrt (hy x)
      calc (y x * Real.sqrt (y x)) ^ 2
          = y x ^ 2 * (Real.sqrt (y x) * Real.sqrt (y x)) := by ring
        _ = y x ^ 2 * y x := by rw [hsq]
        _ = y x ^ 3 := by ring
    rw [Finset.sum_congr rfl (fun x _ => hfg x),
      Finset.sum_congr rfl (fun x _ => hf2 x),
      Finset.sum_congr rfl (fun x _ => hg2 x)] at hcs
    simpa only [← hAdef, ← hBdef, ← hCdef] using hcs

  have h2 : C ^ 2 ≤ A * D := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun x => y x) (g := fun x => y x ^ 2)
    have hfg : ∀ x, y x * y x ^ 2 = y x ^ 3 := fun x => by ring
    have hf2 : ∀ x, (y x) ^ 2 = y x ^ 2 := fun x => rfl
    have hg2 : ∀ x, (y x ^ 2) ^ 2 = y x ^ 4 := fun x => by ring
    rw [Finset.sum_congr rfl (fun x _ => hfg x),
      Finset.sum_congr rfl (fun x _ => hf2 x),
      Finset.sum_congr rfl (fun x _ => hg2 x)] at hcs
    simpa only [← hAdef, ← hCdef, ← hDdef] using hcs

  have h4 : A ^ 4 ≤ B ^ 2 * (A * D) := by
    calc A ^ 4 = (A ^ 2) ^ 2 := by ring
      _ ≤ (B * C) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = B ^ 2 * C ^ 2 := by ring
      _ ≤ B ^ 2 * (A * D) := by
          apply mul_le_mul_of_nonneg_left h2 (by positivity)
  rcases eq_or_lt_of_le hAnn with hA0 | hApos
  · have hall : ∀ x, y x = 0 := by
      intro x
      have hx2 : y x ^ 2 = 0 := by
        have hle : y x ^ 2 ≤ A := by
          rw [hAdef]
          exact Finset.single_le_sum (fun i _ => pow_nonneg (hy i) 2) (Finset.mem_univ x)
        rw [← hA0] at hle
        exact le_antisymm hle (pow_nonneg (hy x) 2)
      exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp hx2
    have hA0' : A = 0 := hA0.symm
    rw [hA0']
    have hB0 : B = 0 := by
      rw [hBdef]
      exact Finset.sum_eq_zero (fun x _ => hall x)
    rw [hB0]
    simp
  · have hdiv : A ^ 3 ≤ B ^ 2 * D := by
      have hkey : A * A ^ 3 ≤ A * (B ^ 2 * D) := by
        calc A * A ^ 3 = A ^ 4 := by ring
          _ ≤ B ^ 2 * (A * D) := h4
          _ = A * (B ^ 2 * D) := by ring
      exact le_of_mul_le_mul_left hkey hApos
    simpa only [← hAdef, ← hBdef, ← hDdef] using hdiv

/-- If the fourth moment is at most `T` and `c` is positive, the number of coordinates with
fourth power at least `c`, multiplied by `c`, is at most `T` [HallgrenHarrow2008]. -/
theorem card_bad_of_fourth_moment {X : Type} [Fintype X] (y : X → ℝ) (hy : ∀ x, 0 ≤ y x)
    {T c : ℝ} (_hc : 0 < c) (hT : ∑ x, y x ^ 4 ≤ T) :
    ((Finset.univ.filter (fun x => c ≤ y x ^ 4)).card : ℝ) * c ≤ T := by
  set S : Finset X := Finset.univ.filter (fun x => c ≤ y x ^ 4) with hS
  have h1 : ∑ x ∈ S, c ≤ ∑ x ∈ S, y x ^ 4 := by
    apply Finset.sum_le_sum
    intro x hx
    have hx' : x ∈ S := hx
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    exact hx'
  have h2 : (∑ x ∈ S, y x ^ 4) ≤ T := by
    refine le_trans ?_ hT
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro x _ _
    exact pow_nonneg (hy x) 4
  have h3 : (∑ x ∈ S, c) = (S.card : ℝ) * c := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [h3] at h1
  exact le_trans h1 h2

/-- A nonnegative vector on `ZMod N` with squared norm one and fourth moment at most `1 / (N * β
^ 2)` has squared sum at least `N * β ^ 2` when `β` is positive [HallgrenHarrow2008]. -/
theorem theorem12_random_circuits_dispersing
    (N : ℕ) [NeZero N] (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β)
    (y : ZMod N → ℝ) (hy : ∀ x, 0 ≤ y x) (hunit : ∑ x, y x ^ 2 = 1)
    (hQ : ∑ x, y x ^ 4 ≤ 1 / ((N:ℝ) * β ^ 2)) :
    (N:ℝ) * β ^ 2 ≤ (∑ x, y x) ^ 2 := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hNβ : (0:ℝ) < (N:ℝ) * β ^ 2 := by positivity
  have hmain := l1_ge_fourth_moment y hy
  rw [hunit] at hmain
  norm_num at hmain

  have hDpos : (0:ℝ) < ∑ x, y x ^ 4 := by
    rcases eq_or_lt_of_le (Finset.sum_nonneg (fun x _ => pow_nonneg (hy x) 4)) with h0 | hpos
    · exfalso
      rw [← h0] at hmain
      simp at hmain
      linarith
    · exact hpos
  have hmain' : 1 ≤ (∑ x, y x) ^ 2 * (∑ x, y x ^ 4) := hmain
  have hDle : (∑ x, y x ^ 4) ≤ 1 / ((N:ℝ) * β ^ 2) := hQ
  have hDpos' : (0:ℝ) < 1 / ((N:ℝ) * β ^ 2) := by positivity
  have hstep : 1 ≤ (∑ x, y x) ^ 2 * (1 / ((N:ℝ) * β ^ 2)) := by
    calc (1:ℝ) ≤ (∑ x, y x) ^ 2 * (∑ x, y x ^ 4) := hmain'
      _ ≤ (∑ x, y x) ^ 2 * (1 / ((N:ℝ) * β ^ 2)) :=
          mul_le_mul_of_nonneg_left hDle (by positivity)

  have h2 : 1 * ((N:ℝ) * β ^ 2)
      ≤ ((∑ x, y x) ^ 2 * (1 / ((N:ℝ) * β ^ 2))) * ((N:ℝ) * β ^ 2) :=
    mul_le_mul_of_nonneg_right hstep hNβ.le
  have heq : ((∑ x, y x) ^ 2 * (1 / ((N:ℝ) * β ^ 2))) * ((N:ℝ) * β ^ 2)
      = (∑ x, y x) ^ 2 := by
    field_simp
  rw [heq] at h2
  simpa using h2

/-- A string of `n` Pauli labels represented by a function from `Fin n` to `Fin 4`. -/
abbrev PauliString (n : ℕ) := Fin n → Fin 4

/-- The Pauli weight equal to `1 / 2 ^ n` at the zero string and `1 / (4 ^ n + 2 ^ n)` at every
nonzero string. -/
noncomputable def stationaryWeight (n : ℕ) (p : PauliString n) : ℝ :=
  if p = 0 then (1:ℝ) / (2:ℝ)^n else 1 / ((4:ℝ)^n + (2:ℝ)^n)

/-- The linear update averaging over ordered distinct coordinate pairs, fixing a zero pair and
replacing a nonzero pair uniformly among its fifteen nonzero values. For fewer than two
coordinates, the update is the identity [HallgrenHarrow2008]. -/
noncomputable def randomCircuitStep (n : ℕ) (μ : PauliString n → ℝ) : PauliString n → ℝ :=
  fun q =>
    if n < 2 then μ q
    else
      (1 / (((n * (n - 1) : ℕ)) : ℝ)) *
        ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then
          (∑ p : PauliString n,
            μ p *
              (if p i = 0 ∧ p j = 0 then
                (if q = p then 1 else 0)
               else if q i = 0 ∧ q j = 0 then 0
               else if (∀ k : Fin n, k ≠ i → k ≠ j → q k = p k) then (1 / 15 : ℝ)
               else 0))
        else 0

/-- The proposed Pauli weights equal `1 / 2 ^ n` at zero and `1 / (4 ^ n + 2 ^ n)` at every
nonzero string [HallgrenHarrow2008]. -/
theorem lemma13_stationary_values (n : ℕ) :
    stationaryWeight n 0 = (1:ℝ) / (2:ℝ)^n ∧
      ∀ p : PauliString n, p ≠ 0 →
        stationaryWeight n p = (1:ℝ) / ((4:ℝ)^n + (2:ℝ)^n) := by
  refine ⟨?_, ?_⟩
  · simp [stationaryWeight]
  · intro p hp
    simp [stationaryWeight, hp]

/-- The proposed Pauli weights sum to one [HallgrenHarrow2008]. -/
theorem stationaryWeight_sum (n : ℕ) :
    ∑ p : PauliString n, stationaryWeight n p = 1 := by
  classical
  have hcard : Fintype.card (PauliString n) = 4 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hz : stationaryWeight n 0 = 1 / (2:ℝ)^n := by simp [stationaryWeight]
  have hconst : ∀ p ∈ (Finset.univ.erase (0 : PauliString n)),
      stationaryWeight n p = 1 / ((4:ℝ)^n + (2:ℝ)^n) := by
    intro p hp
    have hpne : p ≠ 0 := Finset.ne_of_mem_erase hp
    simp [stationaryWeight, hpne]
  have hsum_erase : ∑ p ∈ (Finset.univ.erase (0 : PauliString n)), stationaryWeight n p
      = ((Finset.univ.erase (0 : PauliString n)).card : ℝ)
          * (1 / ((4:ℝ)^n + (2:ℝ)^n)) := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard_erase : (Finset.univ.erase (0 : PauliString n)).card = 4 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  have hsplit : ∑ p : PauliString n, stationaryWeight n p
      = stationaryWeight n 0
        + ∑ p ∈ (Finset.univ.erase (0 : PauliString n)), stationaryWeight n p := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (PauliString n))
      (fun p => stationaryWeight n p) (Finset.mem_univ (0 : PauliString n))
    rw [← h]
    ring
  rw [hsplit, hz, hsum_erase, hcard_erase]
  have h4sub : (1:ℕ) ≤ 4 ^ n := by
    simpa using Nat.pow_le_pow_left (show (1:ℕ) ≤ 4 by norm_num) n
  have hcast : ((4 ^ n - 1 : ℕ) : ℝ) = (4:ℝ)^n - 1 := by
    rw [Nat.cast_sub h4sub]
    push_cast
    ring
  rw [hcast]
  have h2 : (0:ℝ) < (2:ℝ)^n := by positivity
  have h2n : (2:ℝ)^n ≠ 0 := ne_of_gt h2
  have h4n : (4:ℝ)^n + (2:ℝ)^n ≠ 0 := by positivity
  have hpow : (2:ℝ) ^ (n * 2) = (4:ℝ) ^ n := by
    rw [mul_comm, pow_mul]
    norm_num
  field_simp
  ring_nf
  rw [hpow]

/-- For `n ≥ 2`, the proposed Pauli weights are positive on nonzero strings, sum to one, and
assign weight `1 / 2 ^ n` to zero [HallgrenHarrow2008]. -/
theorem lemma13_markov_chain_properties (n : ℕ) (_hn : 2 ≤ n) :
    (∀ p : PauliString n, p ≠ 0 → 0 < stationaryWeight n p) ∧
    (∑ p : PauliString n, stationaryWeight n p = 1) ∧
    (stationaryWeight n 0 = (1:ℝ) / (2:ℝ)^n) := by
  refine ⟨?_, stationaryWeight_sum n, ?_⟩
  · intro p hp
    rw [stationaryWeight, ite_eq_right hp]
    positivity
  · simp [stationaryWeight]

/-- For fixed `c ≥ 2` and `0 < δ ≤ 1`, the query recurrence satisfies the stated polynomial
bound, and the assumed bounds on the two classical correction terms imply the stated upper
bound on `p` [HallgrenHarrow2008]. -/
theorem theorem2_superpolynomial_speedup
    (c : ℕ) (hc : 2 ≤ c) {δ : ℝ} (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) :
    (∀ n k : ℕ, c ≤ n → 2 ^ k ≤ n → findQueryCount c k ≤ n ^ (c + 1)) ∧
    (∀ (n Q ℓ : ℕ) (M cc : ℝ), 1 < M → 0 < cc →
      ∀ p : ℝ, p ≤ 1 / 2 + max ((Q:ℝ) / (M ^ (1/3:ℝ) - (Q:ℝ)))
          ((Q:ℝ) * (Real.logb 2 M / 3) ^ (-(ℓ:ℤ))) →
      (Q:ℝ) / (M ^ (1/3:ℝ) - (Q:ℝ)) ≤ (n:ℝ) ^ (-(cc * Real.logb 2 (n:ℝ))) →
      (Q:ℝ) * (Real.logb 2 M / 3) ^ (-(ℓ:ℤ))
        ≤ (n:ℝ) ^ (-(cc * Real.logb 2 (n:ℝ))) →
      p ≤ 1 / 2 + (n:ℝ) ^ (-(cc * Real.logb 2 (n:ℝ)))) := by
  refine ⟨fun n k hn hk => findQueryCount_polynomial c k n hc hn hk, ?_⟩
  intro n Q ℓ M cc hM hc' p hb h1 h2
  exact theorem6_classical_superpolynomial_bound n Q ℓ hM hc' p hb h1 h2

end Qatlib.Papers.AnyCircuit08.MainResults
