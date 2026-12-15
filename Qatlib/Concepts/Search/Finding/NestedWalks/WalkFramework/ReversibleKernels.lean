/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Walks.WalkSearch.TwoLevelLower
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-!
# Finite reversible walks and their stationary amplitudes

A finite walk has a row-stochastic kernel and a positive, normalized reversible law.
The square-root discriminant is its Euclidean representation. Its absolute spectral gap is
measured by the operator norm after removing the stationary direction. We relate this model to
the stationary edge state of the Szegedy walk [Szegedy2004].
-/

namespace Qatlib.Concepts.NestedWalks.WalkFramework

open Matrix
open Qatlib.Concepts.WalkSearch.TwoLevelLower
open Qatlib.Foundations.PureStateMath
open scoped BigOperators Matrix.Norms.L2Operator

/-- A probability distribution on a finite type. -/
structure FiniteLaw (X : Type*) [Fintype X] where
  /-- Probability of an individual basis label. -/
  mass : X → ℝ
  /-- Every probability is nonnegative. -/
  nonneg : ∀ x, 0 ≤ mass x
  /-- The total probability is one. -/
  total : ∑ x, mass x = 1

/-- A finite stochastic kernel with a positive reversible law. -/
structure ReversibleKernel (X : Type*) [Fintype X] where
  /-- Transition probabilities, indexed by source and destination. -/
  step : X → X → ℝ
  /-- Each row is a probability distribution. -/
  stochastic : IsTransitionMatrix step
  /-- The reversible law. -/
  law : FiniteLaw X
  /-- Each state has positive stationary mass. -/
  positive : ∀ x, 0 < law.mass x
  /-- The detailed balance equations. -/
  balance : IsReversible step law.mass

namespace ReversibleKernel

variable {X : Type*} [Fintype X] (K : ReversibleKernel X)

/-- Detailed balance and row stochasticity imply stationarity. -/
theorem stationary : IsStationary K.step K.law.mass :=
  reversible_stationary K.stochastic ⟨K.law.nonneg, K.law.total⟩ K.balance

/-- Each conditional transition law, viewed as a distribution for coherent preparation. -/
def row (x : X) : FiniteLaw X :=
  ⟨K.step x, K.stochastic.1 x, K.stochastic.2 x⟩

/-- The symmetric square-root discriminant of the reversible kernel. -/
noncomputable def discriminant : Matrix X X ℝ :=
  Matrix.of fun x y => Real.sqrt (K.step x y * K.step y x)

/-- The normalized stationary amplitude written in real coordinates. -/
noncomputable def stationaryAmplitude (x : X) : ℝ := Real.sqrt (K.law.mass x)

/-- The stationary direction has squared Euclidean length one. -/
theorem stationary_amplitude_sq_sum : ∑ x, K.stationaryAmplitude x ^ 2 = 1 := by
  simpa only [stationaryAmplitude, Real.sq_sqrt (K.law.nonneg _)] using K.law.total

/-- The discriminant intertwines the transition operator with square-root weighting. -/
theorem discriminant_entry_mul_amplitude (x y : X) :
    K.discriminant x y * K.stationaryAmplitude y =
      K.stationaryAmplitude x * K.step x y := by
  change Real.sqrt (K.step x y * K.step y x) * Real.sqrt (K.law.mass y) =
    Real.sqrt (K.law.mass x) * K.step x y
  rw [← Real.sqrt_mul (mul_nonneg (K.stochastic.1 x y) (K.stochastic.1 y x)),
    mul_assoc, mul_comm (K.step y x), ← K.balance x y, ← mul_assoc,
    mul_comm (K.step x y) (K.law.mass x), mul_assoc,
    Real.sqrt_mul (K.law.nonneg x), ← sq, Real.sqrt_sq (K.stochastic.1 x y)]

/-- The discriminant fixes the square-root stationary law. -/
theorem discriminant_fixes_amplitude :
    K.discriminant.mulVec K.stationaryAmplitude = K.stationaryAmplitude := by
  funext x
  simp only [Matrix.mulVec, dotProduct, discriminant_entry_mul_amplitude,
    ← Finset.mul_sum, K.stochastic.2 x, mul_one]

/-- The kernel is primitive when one common power has positive probability between every
ordered pair of states. This is the finite irreducibility and aperiodicity condition. -/
def IsErgodic [DecidableEq X] : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ x y, 0 < ((Matrix.of K.step : Matrix X X ℝ) ^ n) x y

variable [DecidableEq X]

/-- The orthogonal projector onto the real stationary amplitude. -/
noncomputable def stationaryProjector : Matrix X X ℝ :=
  Matrix.of fun x y => K.stationaryAmplitude x * K.stationaryAmplitude y

/-- The absolute spectral gap, using the Euclidean operator norm on the stationary complement. -/
noncomputable def absoluteGap : ℝ := 1 - ‖K.discriminant - K.stationaryProjector‖

/-- A common positive lower bound on the absolute gaps of a family of kernels. -/
def UniformGap {A : Type*} (family : A → ReversibleKernel X) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ a, δ ≤ (family a).absoluteGap

omit [DecidableEq X] in
/-- The discriminant preserves the stationary projector on the left. -/
theorem discriminant_mul_stationaryProjector :
    K.discriminant * K.stationaryProjector = K.stationaryProjector := by
  ext x y
  change (∑ i, K.discriminant x i * (K.stationaryAmplitude i * K.stationaryAmplitude y)) =
    K.stationaryAmplitude x * K.stationaryAmplitude y
  simp only [← mul_assoc, ← Finset.sum_mul]
  exact congrArg (· * K.stationaryAmplitude y) (congrFun K.discriminant_fixes_amplitude x)

omit [DecidableEq X] in
/-- The stationary projector also commutes with the discriminant. -/
theorem stationaryProjector_mul_discriminant :
    K.stationaryProjector * K.discriminant = K.stationaryProjector := by
  have hD : K.discriminant.transpose = K.discriminant := by
    ext x y
    exact congrArg Real.sqrt (mul_comm _ _)
  have hP : K.stationaryProjector.transpose = K.stationaryProjector := by
    ext x y
    exact mul_comm _ _
  have h := congrArg Matrix.transpose K.discriminant_mul_stationaryProjector
  rwa [Matrix.transpose_mul, hD, hP] at h

omit [DecidableEq X] in
/-- Projecting twice onto the normalized stationary direction equals projecting once. -/
theorem stationaryProjector_mul_self :
    K.stationaryProjector * K.stationaryProjector = K.stationaryProjector := by
  ext x y
  change (∑ i, (K.stationaryAmplitude x * K.stationaryAmplitude i) *
    (K.stationaryAmplitude i * K.stationaryAmplitude y)) =
    K.stationaryAmplitude x * K.stationaryAmplitude y
  calc
    _ = ∑ i, (K.stationaryAmplitude x * K.stationaryAmplitude y) *
        K.stationaryAmplitude i ^ 2 := Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [← Finset.mul_sum, stationary_amplitude_sq_sum, mul_one]

/-- Every positive power differs from the stationary projector by the corresponding power
of the centered discriminant. -/
theorem discriminant_pow_sub_stationaryProjector (n : ℕ) :
    K.discriminant ^ (n + 1) - K.stationaryProjector =
      (K.discriminant - K.stationaryProjector) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (K.discriminant - K.stationaryProjector), ← ih]
    have hfix : ∀ m : ℕ, K.discriminant ^ m * K.stationaryProjector = K.stationaryProjector := by
      intro m
      induction m with
      | zero => simp
      | succ m hm =>
        rw [pow_succ, Matrix.mul_assoc, K.discriminant_mul_stationaryProjector, hm]
    rw [pow_succ K.discriminant, mul_sub, sub_mul, sub_mul, K.stationaryProjector_mul_discriminant,
      K.stationaryProjector_mul_self, hfix, sub_self, sub_zero]

/-- A positive absolute gap gives geometric relaxation in Euclidean operator norm. -/
theorem mixing_bound (n : ℕ) :
    ‖K.discriminant ^ (n + 1) - K.stationaryProjector‖ ≤ (1 - K.absoluteGap) ^ (n + 1) := by
  rw [K.discriminant_pow_sub_stationaryProjector, absoluteGap, sub_sub_cancel]
  exact norm_pow_le' _ (Nat.succ_pos n)

/-- One family-wide lower gap yields a uniform operator-norm mixing rate. -/
theorem uniform_mixing_bound {A : Type*} (family : A → ReversibleKernel X) (δ : ℝ)
    (h : UniformGap family δ) (a : A) (n : ℕ) :
    ‖(family a).discriminant ^ (n + 1) - (family a).stationaryProjector‖ ≤
      (1 - δ) ^ (n + 1) := by
  refine ((family a).mixing_bound n).trans (pow_le_pow_left₀ ?_ (sub_le_sub_left (h.2 a) 1) _)
  rw [absoluteGap, sub_sub_cancel]
  exact norm_nonneg _

/-- The stationary edge amplitudes are normalized and fixed by the unitary walk. -/
theorem stationary_edge_state :
    Normalized (SzegedyEmbedState K.step K.law.mass) ∧
    SzegedyWalk K.step *ᵥ SzegedyEmbedState K.step K.law.mass =
      SzegedyEmbedState K.step K.law.mass :=
  ⟨normalized_szegedyEmbedState K.step K.stochastic K.law.nonneg K.law.total,
    szegedyWalk_fixes_stationary K.step K.stochastic K.balance⟩

end ReversibleKernel
end Qatlib.Concepts.NestedWalks.WalkFramework
