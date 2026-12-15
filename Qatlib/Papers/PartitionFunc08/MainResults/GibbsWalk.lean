/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.StochasticFrame.Reflection
public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.StochasticFrame.SwapCompression
public import Qatlib.Papers.PartitionFunc08.MainResults.MainTheorem
public import Qatlib.Papers.PartitionFunc08.MainResults.StatePreparation
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

@[expose] public section

/-!
# Gibbs weights and the stationary walk vector

For [WocjanEtAl2009a], Sections 2 and 3, detailed balance with the Gibbs weights
constructs the common fixed vector of the two Szegedy range reflections. Its position
marginal is the Gibbs law, so the mean of the controlled-rotation probability is the
actual ratio of partition functions. Composing estimates of those means targets the
partition function at the last temperature. The result takes per-ratio accuracy as input.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators
open Qatlib.Foundations.MatrixGeometry.StochasticFrame
open Qatlib.Papers.PartitionFunc08.MainResults.StatePreparation
open Qatlib.Papers.PartitionFunc08.MainResults.MainTheorem
open Qatlib.Papers.PartitionFunc08.MainResults

namespace Qatlib.Papers.PartitionFunc08.MainResults.GibbsWalk

variable {X : Type*} [Fintype X] [Nonempty X]

/-- The Gibbs position marginal at inverse temperature `β`. -/
def gibbsProbability (E : X → ℝ) (β : ℝ) (x : X) : ℝ :=
  gibbsWeight β E x / gibbsPartition β E

/-- The Gibbs partition function is positive on any nonempty finite configuration space. -/
theorem partition_pos (E : X → ℝ) (β : ℝ) : 0 < gibbsPartition β E :=
  Finset.sum_pos (fun x _ => Real.exp_pos (-(β * E x))) Finset.univ_nonempty

/-- The Gibbs probabilities sum to one. -/
theorem sum_gibbsProbability (E : X → ℝ) (β : ℝ) :
    ∑ x, gibbsProbability E β x = 1 := by
  simp only [gibbsProbability, ← Finset.sum_div]
  exact div_self (partition_pos E β).ne'

/-- The Gibbs probability is nonnegative at every configuration. -/
theorem gibbsProbability_nonneg (E : X → ℝ) (β : ℝ) (x : X) :
    0 ≤ gibbsProbability E β x :=
  div_nonneg (Real.exp_nonneg _) (partition_pos E β).le

/-- Scaling the product of consecutive partition ratios by the initial partition function
recovers the final partition function. -/
theorem partition_ratios_telescope (E : X → ℝ) (β : ℕ → ℝ) (n : ℕ) :
    gibbsPartition (β 0) E *
      (∏ i : Fin n, gibbsPartition (β (i + 1)) E / gibbsPartition (β i) E) =
      gibbsPartition (β n) E := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← mul_assoc, ih]
    exact mul_div_cancel₀ _ (partition_pos E (β n)).ne'

variable [DecidableEq X]

/-- The row encoder applied to the square root of the Gibbs probability vector. -/
def state (E : X → ℝ) (β : ℝ) (P : Matrix X X ℝ) : X × X → ℂ :=
  rowFrame P *ᵥ fun x => (Real.sqrt (gibbsProbability E β x) : ℂ)

/-- The encoded state amplitude is the square root of the joint Gibbs transition law. -/
theorem state_apply (E : X → ℝ) (β : ℝ) (P : Matrix X X ℝ)
    (x y : X) :
    state E β P (x, y) = (Real.sqrt (gibbsProbability E β x * P x y) : ℂ) := by
  simp only [state, Matrix.mulVec, dotProduct, rowFrame, Matrix.of_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [mul_comm, ← Complex.ofReal_mul, ← Real.sqrt_mul
    (gibbsProbability_nonneg E β x)]

/-- Summing the squared amplitudes over the transition register gives the Gibbs marginal. -/
theorem state_marginal (E : X → ℝ) (β : ℝ) (P : Matrix X X ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ X) (x : X) :
    ∑ y, Complex.normSq (state E β P (x, y)) = gibbsProbability E β x := by
  calc
    _ = ∑ y, gibbsProbability E β x * P x y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [state_apply E β P, Complex.normSq_ofReal]
      exact Real.mul_self_sqrt (mul_nonneg (gibbsProbability_nonneg E β x) (hP.1 x y))
    _ = _ := by
      rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hP, mul_one]

/-- Detailed balance identifies the encoded Gibbs vector in the forward and swapped frames. -/
theorem swap_state (E : X → ℝ) (β : ℝ) (P : Matrix X X ℝ)
    (balance : ∀ x y, gibbsWeight β E x * P x y = gibbsWeight β E y * P y x) :
    swap *ᵥ state E β P = state E β P := by
  rw [state, Matrix.mulVec_mulVec]
  funext ⟨x, y⟩
  rw [swap_frame]
  change (state E β P (y, x)) = state E β P (x, y)
  rw [state_apply E β P, state_apply E β P]
  congr 2
  simp only [gibbsProbability, div_mul_eq_mul_div, balance y x]

/-- The reversible Szegedy step reflects in the forward frame and then in its swap. -/
def walk (P : Matrix X X ℝ) : Matrix (X × X) (X × X) ℂ :=
  rangeReflection (swap * rowFrame P) * rangeReflection (rowFrame P)

omit [Nonempty X] in
/-- Every vector in an isometric frame is fixed by the associated range reflection. -/
private theorem reflect_frame {Y : Type*} [Fintype Y] [DecidableEq Y]
    (C : Matrix Y X ℂ) (hC : Cᴴ * C = 1) (v : X → ℂ) :
    rangeReflection C *ᵥ (C *ᵥ v) = C *ᵥ v := by
  have h : rangeReflection C * C = C := by
    rw [rangeReflection, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hC, Matrix.mul_one,
      Matrix.one_mul, two_smul, add_sub_cancel_right]
  rw [Matrix.mulVec_mulVec, h]

/-- The normalized Gibbs transition amplitudes form a fixed vector of the reversible walk. -/
theorem walk_stationary (E : X → ℝ) (β : ℝ) (P : Matrix X X ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ X)
    (balance : ∀ x y, gibbsWeight β E x * P x y = gibbsWeight β E y * P y x) :
    walk P *ᵥ state E β P = state E β P := by
  have hC := rowFrame_gram P hP
  have hD : (swap (I := X) * rowFrame P)ᴴ * (swap (I := X) * rowFrame P) =
      (1 : Matrix X X ℂ) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (swap (I := X))ᴴ, swap_unitary,
      Matrix.one_mul, hC]
  have hs : (swap (I := X) * rowFrame P) *ᵥ (fun x => (Real.sqrt (gibbsProbability E β x) : ℂ)) =
      state E β P := by
    rw [← Matrix.mulVec_mulVec]
    exact swap_state E β P balance
  change (rangeReflection (swap (I := X) * rowFrame P) * rangeReflection (rowFrame P)) *ᵥ
    state E β P = state E β P
  rw [← Matrix.mulVec_mulVec]
  rw [show rangeReflection (rowFrame P) *ᵥ state E β P = state E β P from
    reflect_frame (rowFrame P) hC _]
  rw [← hs]
  exact reflect_frame (swap (I := X) * rowFrame P) hD _

/-- The mean success probability of the temperature-increment coin evaluated on the encoded
walk state is the ratio of its target and source partition functions. -/
theorem ratio_from_walk_state (E : X → ℝ) (β β' : ℝ) (P : Matrix X X ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ X) :
    (∑ x, (∑ y, Complex.normSq (state E β P (x, y))) *
      Real.exp (-((β' - β) * E x))) = gibbsPartition β' E / gibbsPartition β E := by
  simp_rw [state_marginal E β P hP, gibbsProbability, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp only [gibbsWeight, ← Real.exp_add]
  congr 1
  ring

/-- Estimates of the walk-state means give the final Gibbs partition function with relative
error `ε` and confidence at least three quarters, under the per-ratio accuracy contract of
[WocjanEtAl2009a], Theorem 2. -/
theorem partition_accuracy_from_walk_means
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : X → ℝ) (β : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (P : Fin n → Matrix X X ℝ)
    (hP : ∀ i, P i ∈ Matrix.rowStochastic ℝ X) (Q : Fin n → Ω → ℝ)
    (hQ : ∀ i, Measurable (Q i))
    (hacc : ∀ i : Fin n, 1 - 1 / (4 * (n : ℝ)) ≤
      μ.real (relAccEvent
        (∑ x, (∑ y, Complex.normSq (state E (β i) (P i) (x, y))) *
          Real.exp (-((β (i + 1) - β i) * E x))) (ε / (2 * (n : ℝ))) (Q i))) :
    3 / 4 ≤ μ.real (relAccEvent (gibbsPartition (β n) E) ε
      (fun ω => gibbsPartition (β 0) E * ∏ i, Q i ω)) := by
  rw [← partition_ratios_telescope E β n]
  apply theorem2_composite_scheme μ n hn hε hε' (partition_pos E (β 0))
    _ Q (fun i => div_pos (partition_pos E (β (i + 1))) (partition_pos E (β i))) hQ
  intro i
  simpa only [ratio_from_walk_state E (β i) (β (i + 1)) (P i) (hP i)] using hacc i

end Qatlib.Papers.PartitionFunc08.MainResults.GibbsWalk
