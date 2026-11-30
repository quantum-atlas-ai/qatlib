/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

@[expose] public section

/-!
# The positive-weight, classical and singleton adversary bounds

Fixed source [Anshu, Ben-David and Kundu, *On Query-to-Communication Lifting
for Adversary Bounds*](https://arxiv.org/pdf/2012.03415v1).

Section 2.2.2 of the paper introduces three query complexity lower bounds for a
(possibly partial) Boolean function `f` on `n` bits. Each is the infimum of a
program over nonnegative weights `q(x, i)`, one for an input `x` in the promise
set and an index `i ∈ [n]`; its objective is the largest row sum
`rowSum q x = ∑_i q(x, i)`. The programs differ only in their constraints,
imposed on pairs `x, y` in the promise set with `f(x) ≠ f(y)` and summed over
the coordinates where `x` and `y` differ:

* the positive-weight adversary `adversaryValue` imposes
  `∑_i √(q(x, i) q(y, i)) ≥ 1` (`AdvFeasible`);
* the classical adversary `classicalAdversaryValue` imposes
  `∑_i min(q(x, i), q(y, i)) ≥ 1` (`CAdvFeasible`);
* the singleton adversary `singletonAdversaryValue` keeps the constraints of
  the positive-weight adversary, but only for pairs at Hamming distance one
  (`AdvOneFeasible`).

The module proves the relations between these three quantities:

* `adv_le_cAdv`: `Adv(f) ≤ CAdv(f)`, because `min(a, b) ≤ √(a b)` for
  nonnegative weights makes every classical scheme positive-weight feasible;
* `cAdv_le_two_adv_sq`: `CAdv(f) ≤ 2 Adv(f)²`, by the rescaling argument for
  Theorem 30 of the paper;
* `theorem9_adversary_quadratic`: the two inequalities together, which is
  Theorem 9 of the paper;
* `advOne_le_adv`: `Adv₁(f) ≤ Adv(f)`, because the singleton program has
  fewer constraints.

Weights are indexed by every string of `Fin n → Bool`. Setting them to zero
off the promise set preserves the row bound of a nonempty promise, and the
empty promise has value zero in this model.

Not covered: the relations and communication problems of Section 2.3, the
bounds against block sensitivity and approximate degree (Lemma 2 and
Theorems 7, 8), and the lifting theorems for communication complexity.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Finset

namespace Qatlib.Papers.LiftAdversary20.MainResults

variable {n : ℕ}

noncomputable section

/-- A (possibly partial) Boolean function on `n` bits: a promise set and a
value, which matters only on the promise set. -/
structure PartialBoolFun (n : ℕ) where
  /-- The promise set `Dom(f) ⊆ {0, 1}^n`. -/
  domain : Set (Fin n → Bool)
  /-- The value of `f` (only meaningful on `domain`). -/
  value : (Fin n → Bool) → Bool

/-- The row sum `∑_i q(x, i)`, the paper's objective at input `x`. -/
def rowSum (q : (Fin n → Bool) → Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i, q x i

/-- The weights vanish outside the promise set. -/
def ZeroOutside (f : PartialBoolFun n) (q : (Fin n → Bool) → Fin n → ℝ) : Prop :=
  ∀ x, x ∉ f.domain → ∀ i, q x i = 0

/-- Feasibility of a weight scheme for the positive-weight adversary: the
weights are nonnegative, vanish off the promise set, and every pair of promised
inputs with different values has geometric-mean sum at least one over the
coordinates where they differ. -/
def AdvFeasible (f : PartialBoolFun n) (q : (Fin n → Bool) → Fin n → ℝ) : Prop :=
  (∀ x i, 0 ≤ q x i) ∧ ZeroOutside f q ∧
    ∀ x y, x ∈ f.domain → y ∈ f.domain → f.value x ≠ f.value y →
      1 ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), Real.sqrt (q x i * q y i)

/-- Feasibility of a weight scheme for the classical adversary: as for the
positive-weight adversary, but the constraints use the minimum of the weights
instead of their geometric mean. -/
def CAdvFeasible (f : PartialBoolFun n) (q : (Fin n → Bool) → Fin n → ℝ) : Prop :=
  (∀ x i, 0 ≤ q x i) ∧ ZeroOutside f q ∧
    ∀ x y, x ∈ f.domain → y ∈ f.domain → f.value x ≠ f.value y →
      1 ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), min (q x i) (q y i)

/-- Feasibility of a weight scheme for the singleton adversary: the
positive-weight constraints, imposed only on pairs at Hamming distance one. -/
def AdvOneFeasible (f : PartialBoolFun n) (q : (Fin n → Bool) → Fin n → ℝ) : Prop :=
  (∀ x i, 0 ≤ q x i) ∧ ZeroOutside f q ∧
    ∀ x y, x ∈ f.domain → y ∈ f.domain → f.value x ≠ f.value y →
      (∃ i : Fin n, x i ≠ y i ∧ ∀ j : Fin n, j ≠ i → x j = y j) →
        1 ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), Real.sqrt (q x i * q y i)

/-- `Adv(f)`: the least bound on the row sums of a feasible scheme for the
positive-weight adversary. -/
noncomputable def adversaryValue (f : PartialBoolFun n) : ℝ :=
  sInf {M : ℝ | ∃ q : (Fin n → Bool) → Fin n → ℝ,
    AdvFeasible f q ∧ ∀ x, rowSum q x ≤ M}

/-- `CAdv(f)`: the least bound on the row sums of a feasible scheme for the
classical adversary. -/
noncomputable def classicalAdversaryValue (f : PartialBoolFun n) : ℝ :=
  sInf {M : ℝ | ∃ q : (Fin n → Bool) → Fin n → ℝ,
    CAdvFeasible f q ∧ ∀ x, rowSum q x ≤ M}

/-- `Adv₁(f)`: the least bound on the row sums of a feasible scheme for the
singleton adversary. -/
noncomputable def singletonAdversaryValue (f : PartialBoolFun n) : ℝ :=
  sInf {M : ℝ | ∃ q : (Fin n → Bool) → Fin n → ℝ,
    AdvOneFeasible f q ∧ ∀ x, rowSum q x ≤ M}

/-- Bound set of `Adv(f)`: the row bounds realised by positive-weight
feasible schemes. -/
def advBoundSet (f : PartialBoolFun n) : Set ℝ :=
  {M : ℝ | ∃ q : (Fin n → Bool) → Fin n → ℝ, AdvFeasible f q ∧ ∀ x, rowSum q x ≤ M}

/-- Bound set of `CAdv(f)`: the row bounds realised by classically feasible
schemes. -/
def cAdvBoundSet (f : PartialBoolFun n) : Set ℝ :=
  {M : ℝ | ∃ q : (Fin n → Bool) → Fin n → ℝ, CAdvFeasible f q ∧ ∀ x, rowSum q x ≤ M}

/-- Bound set of `Adv₁(f)`: the row bounds realised by singleton feasible
schemes. -/
def advOneBoundSet (f : PartialBoolFun n) : Set ℝ :=
  {M : ℝ | ∃ q : (Fin n → Bool) → Fin n → ℝ, AdvOneFeasible f q ∧ ∀ x, rowSum q x ≤ M}

/-- `Adv(f)` is the infimum of its bound set. -/
theorem adversaryValue_eq (f : PartialBoolFun n) : adversaryValue f = sInf (advBoundSet f) := rfl

/-- `CAdv(f)` is the infimum of its bound set. -/
theorem classicalAdversaryValue_eq (f : PartialBoolFun n) :
    classicalAdversaryValue f = sInf (cAdvBoundSet f) := rfl

/-- `Adv₁(f)` is the infimum of its bound set. -/
theorem singletonAdversaryValue_eq (f : PartialBoolFun n) :
    singletonAdversaryValue f = sInf (advOneBoundSet f) := rfl

/-! ## The bound sets are nonempty and bounded below -/

/-- A nonnegative weight scheme has nonnegative row sums. -/
lemma rowSum_nonneg {q : (Fin n → Bool) → Fin n → ℝ}
    (hq : ∀ x i, 0 ≤ q x i) (x : Fin n → Bool) : 0 ≤ rowSum q x :=
  Finset.sum_nonneg (fun i _ => hq x i)

/-- The `Adv` bound set is bounded below by zero. -/
lemma advBoundSet_bddBelow (f : PartialBoolFun n) : BddBelow (advBoundSet f) := by
  refine ⟨0, ?_⟩
  rintro M ⟨q, hq, hrows⟩
  exact le_trans (rowSum_nonneg hq.1 (fun _ => false)) (hrows _)

/-- The `CAdv` bound set is bounded below by zero. -/
lemma cAdvBoundSet_bddBelow (f : PartialBoolFun n) : BddBelow (cAdvBoundSet f) := by
  refine ⟨0, ?_⟩
  rintro M ⟨q, hq, hrows⟩
  exact le_trans (rowSum_nonneg hq.1 (fun _ => false)) (hrows _)

/-- The `Adv₁` bound set is bounded below by zero. -/
lemma advOneBoundSet_bddBelow (f : PartialBoolFun n) : BddBelow (advOneBoundSet f) := by
  refine ⟨0, ?_⟩
  rintro M ⟨q, hq, hrows⟩
  exact le_trans (rowSum_nonneg hq.1 (fun _ => false)) (hrows _)

/-- The unit weight scheme: weight one on every coordinate of a promised input
and weight zero elsewhere. -/
def unitScheme (f : PartialBoolFun n) : (Fin n → Bool) → Fin n → ℝ :=
  fun x _ => if x ∈ f.domain then (1 : ℝ) else 0

/-- The unit scheme is pointwise nonnegative. -/
lemma unitScheme_nonneg (f : PartialBoolFun n) : ∀ x i, 0 ≤ unitScheme f x i := by
  intro x i; unfold unitScheme; split_ifs <;> norm_num

/-- The unit scheme vanishes outside the promise set. -/
lemma unitScheme_zeroOutside (f : PartialBoolFun n) : ZeroOutside f (unitScheme f) := by
  intro x hx i; unfold unitScheme; simp [hx]

/-- Distinct Boolean strings differ in some coordinate. -/
lemma unitScheme_ne_zero {x y : Fin n → Bool} (hxy : x ≠ y) :
    ∃ i : Fin n, x i ≠ y i := by
  by_contra h
  push Not at h
  exact hxy (funext h)

/-- The unit scheme satisfies the `Adv` constraint on every pair of promised
inputs with different values. -/
lemma unitScheme_adv_le_sum {f : PartialBoolFun n} {x y : Fin n → Bool}
    (hx : x ∈ f.domain) (hy : y ∈ f.domain) (hval : f.value x ≠ f.value y) :
    1 ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i),
      Real.sqrt (unitScheme f x i * unitScheme f y i) := by
  have hxy : x ≠ y := by
    intro h; exact hval (by rw [h])
  obtain ⟨i, hi⟩ := unitScheme_ne_zero hxy
  have hmem : i ∈ Finset.univ.filter (fun i => x i ≠ y i) := by simp [hi]
  have hxi : unitScheme f x i = 1 := by unfold unitScheme; simp [hx]
  have hyi : unitScheme f y i = 1 := by unfold unitScheme; simp [hy]
  have hterm : Real.sqrt (unitScheme f x i * unitScheme f y i) = (1 : ℝ) := by
    rw [hxi, hyi, one_mul, Real.sqrt_one]
  calc (1 : ℝ) = Real.sqrt (unitScheme f x i * unitScheme f y i) := hterm.symm
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j => x j ≠ y j),
          Real.sqrt (unitScheme f x j * unitScheme f y j) := by
        refine Finset.single_le_sum (f := fun j =>
          Real.sqrt (unitScheme f x j * unitScheme f y j)) ?_ hmem
        intro j _
        exact Real.sqrt_nonneg _

/-- The `Adv` bound set is nonempty: the unit scheme has row sums at most `n`. -/
lemma advBoundSet_nonempty (f : PartialBoolFun n) : (advBoundSet f).Nonempty := by
  refine ⟨(n : ℝ), unitScheme f, ?_, ?_⟩
  · refine ⟨unitScheme_nonneg f, unitScheme_zeroOutside f, ?_⟩
    intro x y hx hy hval
    exact unitScheme_adv_le_sum hx hy hval
  · intro x
    unfold rowSum unitScheme
    calc (∑ i : Fin n, if x ∈ f.domain then (1 : ℝ) else 0)
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          split_ifs <;> norm_num
      _ = (n : ℝ) := by simp

/-- The `CAdv` bound set is nonempty: the unit scheme has row sums at most `n`. -/
lemma cAdvBoundSet_nonempty (f : PartialBoolFun n) : (cAdvBoundSet f).Nonempty := by
  refine ⟨(n : ℝ), unitScheme f, ?_, ?_⟩
  · refine ⟨unitScheme_nonneg f, unitScheme_zeroOutside f, ?_⟩
    intro x y hx hy hval
    have hxy : x ≠ y := by intro h; exact hval (by rw [h])
    obtain ⟨i, hi⟩ := unitScheme_ne_zero hxy
    have hmem : i ∈ Finset.univ.filter (fun i => x i ≠ y i) := by simp [hi]
    have hxi : unitScheme f x i = 1 := by unfold unitScheme; simp [hx]
    have hyi : unitScheme f y i = 1 := by unfold unitScheme; simp [hy]
    have hterm : min (unitScheme f x i) (unitScheme f y i) = (1 : ℝ) := by
      rw [hxi, hyi, min_self]
    calc (1 : ℝ) = min (unitScheme f x i) (unitScheme f y i) := hterm.symm
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => x j ≠ y j),
            min (unitScheme f x j) (unitScheme f y j) := by
          refine Finset.single_le_sum (f := fun j =>
            min (unitScheme f x j) (unitScheme f y j)) ?_ hmem
          intro j _
          exact le_min (unitScheme_nonneg f x j) (unitScheme_nonneg f y j)
  · intro x
    unfold rowSum unitScheme
    calc (∑ i : Fin n, if x ∈ f.domain then (1 : ℝ) else 0)
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          split_ifs <;> norm_num
      _ = (n : ℝ) := by simp

/-! ## `Adv ≤ CAdv` -/

/-- For nonnegative `a` and `b`, the minimum is at most the geometric mean. -/
lemma min_le_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ Real.sqrt (a * b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    have hsq : a * a ≤ a * b := mul_le_mul_of_nonneg_left h ha
    calc a = Real.sqrt (a * a) := (Real.sqrt_mul_self ha).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt hsq
  · rw [min_eq_right h]
    have hsq : b * b ≤ a * b := mul_le_mul_of_nonneg_right h hb
    calc b = Real.sqrt (b * b) := (Real.sqrt_mul_self hb).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt hsq

/-- Every classically feasible scheme is feasible for the positive-weight
adversary, because `min(a, b) ≤ √(a b)` for nonnegative `a` and `b`. -/
lemma cAdvFeasible_to_advFeasible {f : PartialBoolFun n} {q : (Fin n → Bool) → Fin n → ℝ}
    (hq : CAdvFeasible f q) : AdvFeasible f q := by
  refine ⟨hq.1, hq.2.1, ?_⟩
  intro x y hx hy hval
  have hmin := hq.2.2 x y hx hy hval
  refine le_trans hmin ?_
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact min_le_sqrt_mul (hq.1 x i) (hq.1 y i)

/-- The positive-weight adversary is at most the classical adversary. The
classical constraints are stronger, so every classical scheme is
positive-weight feasible and the infimum can only drop. -/
theorem adv_le_cAdv (f : PartialBoolFun n) :
    adversaryValue f ≤ classicalAdversaryValue f := by
  rw [adversaryValue_eq, classicalAdversaryValue_eq]
  refine csInf_le_csInf (advBoundSet_bddBelow f) (cAdvBoundSet_nonempty f) ?_
  rintro M ⟨q, hq, hrows⟩
  exact ⟨q, cAdvFeasible_to_advFeasible hq, hrows⟩

/-- `Adv(f)` is nonnegative. -/
lemma adversaryValue_nonneg (f : PartialBoolFun n) : 0 ≤ adversaryValue f := by
  rw [adversaryValue_eq]
  refine le_csInf (advBoundSet_nonempty f) ?_
  rintro M ⟨q, hq, hrows⟩
  exact le_trans (rowSum_nonneg hq.1 (fun _ => false)) (hrows (fun _ => false))

/-! ## `CAdv ≤ 2 Adv²` -/

/-- The rescaling step of Theorem 30 of the paper: a positive-weight feasible
scheme whose row sums are at most `M` becomes classically feasible after all
its weights are multiplied by `2M`. -/
lemma cAdvFeasible_rescale {f : PartialBoolFun n} {q : (Fin n → Bool) → Fin n → ℝ}
    (hq : AdvFeasible f q) {M : ℝ} (hM : 0 ≤ M) (hrows : ∀ x, rowSum q x ≤ M) :
    CAdvFeasible f (fun x i => (2 * M) * q x i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x i
    exact mul_nonneg (by positivity) (hq.1 x i)
  · intro x hx i
    simp [hq.2.1 x hx i]
  · intro x y hx hy hval
    -- `D` is the set of differing coordinates.
    set D : Finset (Fin n) := Finset.univ.filter (fun i => x i ≠ y i) with hD
    set A : ℝ := ∑ i ∈ D, min (q x i) (q y i) with hA
    set B : ℝ := ∑ i ∈ D, max (q x i) (q y i) with hB
    have hA0 : 0 ≤ A := by
      rw [hA]
      exact Finset.sum_nonneg (fun i _ => le_min (hq.1 x i) (hq.1 y i))
    have hB0 : 0 ≤ B := by
      rw [hB]
      exact Finset.sum_nonneg (fun i _ => le_max_of_le_left (hq.1 x i))
    -- The `Adv` constraint, rewritten through `min * max = q x i * q y i`.
    have hconstraint : (1 : ℝ) ≤ ∑ i ∈ D,
        Real.sqrt (min (q x i) (q y i)) * Real.sqrt (max (q x i) (q y i)) := by
      have h := hq.2.2 x y hx hy hval
      refine le_trans h ?_
      rw [hD]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [← Real.sqrt_mul (le_min (hq.1 x i) (hq.1 y i))]
      exact le_of_eq (by rw [← min_mul_max (q x i) (q y i)])
    have hcs : (∑ i ∈ D,
        Real.sqrt (min (q x i) (q y i)) * Real.sqrt (max (q x i) (q y i)))
        ≤ Real.sqrt A * Real.sqrt B := by
      rw [hA, hB]
      exact Real.sum_sqrt_mul_sqrt_le D
        (fun i => le_min (hq.1 x i) (hq.1 y i))
        (fun i => le_max_of_le_left (hq.1 x i))
    have hAB : Real.sqrt A * Real.sqrt B = Real.sqrt (A * B) := by
      rw [Real.sqrt_mul hA0]
    -- Each `max` is at most the sum, so `B ≤ 2M`.
    have hBle : B ≤ 2 * M := by
      rw [hB, hD]
      have hsplit : (∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i),
            max (q x i) (q y i))
          ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), (q x i + q y i) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact max_le_add_of_nonneg (hq.1 x i) (hq.1 y i)
      have hsum : (∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), (q x i + q y i))
          ≤ rowSum q x + rowSum q y := by
        rw [rowSum, rowSum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro i _ _; exact add_nonneg (hq.1 x i) (hq.1 y i)
      have hrows' : rowSum q x + rowSum q y ≤ M + M := by linarith [hrows x, hrows y]
      calc (∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), max (q x i) (q y i))
          ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), (q x i + q y i) := hsplit
        _ ≤ rowSum q x + rowSum q y := hsum
        _ ≤ M + M := hrows'
        _ = 2 * M := by ring
    have hAB1 : (1 : ℝ) ≤ A * (2 * M) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (A * B) := by
        rw [← hAB]; exact le_trans hconstraint hcs
      have hsq : (1 : ℝ) ^ 2 ≤ A * B :=
        (Real.le_sqrt (by norm_num) (mul_nonneg hA0 hB0)).mp h1
      have hmul : A * B ≤ A * (2 * M) := mul_le_mul_of_nonneg_left hBle hA0
      nlinarith
    -- Rewrite the scaled minimum sum as `2M · A`.
    have hscale : (∑ i ∈ D, min ((2 * M) * q x i) ((2 * M) * q y i))
        = (2 * M) * A := by
      rw [hA, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_min_of_nonneg (q x i) (q y i) (by positivity)]
    rw [hscale]
    -- `M = 0` is impossible: it would force `1 ≤ A · 0`.
    have hMpos : 0 < M := by
      rcases eq_or_lt_of_le hM with hM0 | hMpos
      · exfalso
        subst hM0
        have hbad : (1 : ℝ) ≤ 0 := by simpa using hAB1
        linarith
      · exact hMpos
    have hA_lower : 1 / (2 * M) ≤ A := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hAB1]
    have := mul_le_mul_of_nonneg_left hA_lower (by positivity : (0:ℝ) ≤ 2 * M)
    have hpos : (2 * M) * (1 / (2 * M)) = 1 := by field_simp
    nlinarith

/-- The classical adversary is at most twice the square of the positive-weight
adversary (Theorem 30 of the paper). The proof is the rescaling of a
positive-weight feasible scheme by twice its row bound; as the infimum need not
be attained, the bound is first shown for every row bound strictly above
`Adv(f)` and then passed to the limit. -/
theorem cAdv_le_two_adv_sq (f : PartialBoolFun n) :
    classicalAdversaryValue f ≤ 2 * (adversaryValue f) ^ 2 := by
  set m : ℝ := adversaryValue f with hm
  have hm0 : 0 ≤ m := adversaryValue_nonneg f
  -- Show the bound for every `m + ε` and pass to the limit.
  have key : ∀ ε : ℝ, 0 < ε → classicalAdversaryValue f ≤ 2 * (m + ε) ^ 2 := by
    intro ε hε
    have hlt : adversaryValue f < m + ε := by rw [hm]; linarith
    obtain ⟨M, ⟨q, hq, hrows⟩, hMlt⟩ :=
      exists_lt_of_csInf_lt (advBoundSet_nonempty f) (by
        show sInf (advBoundSet f) < m + ε; rwa [← adversaryValue_eq])
    have hMle : M ≤ m + ε := le_of_lt hMlt
    have hM0 : 0 ≤ M := by
      have := rowSum_nonneg hq.1 (fun _ => false)
      linarith [hrows (fun _ => false)]
    have hfeas : CAdvFeasible f (fun x i => (2 * M) * q x i) :=
      cAdvFeasible_rescale hq hM0 hrows
    have hbnd : ∀ x, rowSum (fun x i => (2 * M) * q x i) x ≤ 2 * (m + ε) ^ 2 := by
      intro x
      have hrow : rowSum (fun x i => (2 * M) * q x i) x = (2 * M) * rowSum q x := by
        unfold rowSum; rw [Finset.mul_sum]
      rw [hrow]
      have hqle : rowSum q x ≤ M := hrows x
      have h2M : 0 ≤ 2 * M := by positivity
      calc (2 * M) * rowSum q x ≤ (2 * M) * M := by
            exact mul_le_mul_of_nonneg_left hqle h2M
        _ ≤ 2 * (m + ε) ^ 2 := by nlinarith
    rw [classicalAdversaryValue_eq]
    exact csInf_le (cAdvBoundSet_bddBelow f) ⟨_, hfeas, hbnd⟩
  -- `2 (m+ε)² → 2m²`, so the `inf` is at most `2m²`.
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hmpos : 0 ≤ m := hm0
  set ε : ℝ := min (δ / (4 * m + 2)) 1 with hεdef
  have hεpos : 0 < ε := by
    rw [hεdef]
    apply lt_min
    · positivity
    · norm_num
  have hεle : ε ≤ 1 := min_le_right _ _
  have hden : (0:ℝ) < 4 * m + 2 := by positivity
  have hεbound : ε ≤ δ / (4 * m + 2) := min_le_left _ _
  have hstep : 2 * (m + ε) ^ 2 ≤ 2 * m ^ 2 + δ := by
    have h1 : ε * (4 * m + 2) ≤ δ := by
      have := mul_le_mul_of_nonneg_right hεbound (le_of_lt hden)
      rwa [div_mul_cancel₀ _ (ne_of_gt hden)] at this
    have hε2 : ε ^ 2 ≤ ε := by nlinarith [hεpos, hεle]
    nlinarith
  exact le_trans (key ε hεpos) hstep

/-! ## The relations between the three bounds -/

/-- Theorem 9 of the paper: for every (possibly partial) Boolean function,
`Adv(f) ≤ CAdv(f) ≤ 2 Adv(f)²`. Both inequalities are proved, in `adv_le_cAdv`
and `cAdv_le_two_adv_sq`. -/
theorem theorem9_adversary_quadratic (f : PartialBoolFun n) :
    adversaryValue f ≤ classicalAdversaryValue f ∧
      classicalAdversaryValue f ≤ 2 * (adversaryValue f) ^ 2 :=
  ⟨adv_le_cAdv f, cAdv_le_two_adv_sq f⟩

/-- Every positive-weight feasible scheme is feasible for the singleton
adversary, whose constraints are a subset of the positive-weight constraints. -/
lemma advFeasible_to_advOneFeasible {f : PartialBoolFun n} {q : (Fin n → Bool) → Fin n → ℝ}
    (hq : AdvFeasible f q) : AdvOneFeasible f q := by
  refine ⟨hq.1, hq.2.1, ?_⟩
  intro x y hx hy hval _hdist
  exact hq.2.2 x y hx hy hval

/-- The singleton adversary is at most the positive-weight adversary: the
singleton program keeps only the constraints on pairs at Hamming distance one,
so every positive-weight feasible scheme is singleton feasible and the infimum
can only drop. -/
theorem advOne_le_adv (f : PartialBoolFun n) :
    singletonAdversaryValue f ≤ adversaryValue f := by
  rw [singletonAdversaryValue_eq, adversaryValue_eq]
  refine csInf_le_csInf (advOneBoundSet_bddBelow f) (advBoundSet_nonempty f) ?_
  rintro M ⟨q, hq, hrows⟩
  exact ⟨q, advFeasible_to_advOneFeasible hq, hrows⟩

end
end Qatlib.Papers.LiftAdversary20.MainResults
