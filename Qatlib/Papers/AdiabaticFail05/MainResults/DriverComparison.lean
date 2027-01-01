/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabaticFail05.MainResults.IndependentSuccess
public import Qatlib.Papers.AdiabaticFail05.MainResults.ShortTime
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two drivers for the same Hamming-weight problem

The comparison on page 5 of [FarhiGoldstoneGutmannNagaj2008] keeps
the cost, initial state and physical runtime fixed. At a sufficiently
large multiple of `√n` the local driver succeeds with a prescribed
probability, while the projector driver's success tends to zero.
The latter holds even for driver energy growing linearly with `n`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults.IndependentRegister

open Filter Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Asymptotics Topology Matrix.Norms.L2Operator

/-- The very same Hamming weight, in the numeric basis labels of Theorem 1. -/
def encodedCost (n : ℕ) (z : Fin (2^n)) : ℝ := cost ((bitVecEquiv n).symm z)

/-- Relabeling preserves the unique minimum and sends the zero string to zero. -/
theorem encoded_minima (n : ℕ) : minima (encodedCost n) = {0} := by
  have hz : encodedCost n 0 = 0 := by
    rw [encodedCost, bitVecEquiv_symm_zero]
    exact (cost_minimum _).2.mpr rfl
  ext z
  simp only [minima, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    have he : encodedCost n z = 0 :=
      le_antisymm ((h 0).trans_eq hz) (cost_minimum _).1
    exact (bitVecEquiv n).symm.injective
      (((cost_minimum _).2.mp he).trans (bitVecEquiv_symm_zero n).symm)
  · rintro rfl j
    rw [hz]
    exact (cost_minimum _).1

/-- Probability of the all-zero answer with the projector driver of Eq. (8). -/
def projectorSuccess (n : ℕ) (E T : ℝ) : ℝ :=
  BornProb (evolve (projectorPath (encodedCost n) E T) (Uniform (Fin (2^n))) T) 0

private theorem short_product {E : ℕ → ℝ} {B A : ℝ} (ha : 0 < A)
    (h : ∀ᶠ n in atTop, 0 ≤ E n ∧ E n ≤ B * n) :
    (fun n => E n * (A * Real.sqrt n)) =o[atTop]
      (fun n => Real.sqrt (((2^n : ℕ):ℝ))) := by
  have he : (fun n : ℕ => Real.sqrt (((2^n : ℕ):ℝ))) = fun n => Real.sqrt 2 ^ n := by
    funext n
    push_cast
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm n, pow_mul,
      Real.sq_sqrt (by norm_num)]
  rw [he]
  refine Asymptotics.IsBigO.trans_isLittleO ?_
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 2 Real.one_lt_sqrt_two)
  apply Asymptotics.IsBigO.of_bound (B*A)
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn₁
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have h₂ := Real.sqrt_le_self_iff.mpr (Or.inr h₁)
  rw [Real.norm_of_nonneg (mul_nonneg hn.1 (by positivity)), Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul hn.2 (mul_le_mul_of_nonneg_left h₂ ha.le) (by positivity)
    (hn.1.trans hn.2)).trans_eq (by ring)

/-- For any positive square-root runtime multiplier, the projector driver
fails in the limit for every eventually nonnegative, at most linear energy. -/
theorem projector_vanishes {E : ℕ → ℝ} {B A : ℝ} (ha : 0 < A)
    (h : ∀ᶠ n in atTop, 0 ≤ E n ∧ E n ≤ B * n) :
    Tendsto (fun n => projectorSuccess n (E n) (A * Real.sqrt n)) atTop (𝓝 0) := by
  have hl := projector_failure (N := fun n => 2^n) (h := encodedCost) (K := 1)
    (E := E) (T := fun n => A * Real.sqrt n)
    (ψ := fun n => evolve (projectorPath (encodedCost n) (E n) (A * Real.sqrt n))
      (Uniform (Fin (2^n))))
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))
    (short_product ha h) (by
      filter_upwards [h] with n hn
      exact ⟨hn.1, by positivity, by simp [encoded_minima], evolve_zero _ _,
        evolve_solves (projectorPath_continuous _ _ _) _ _⟩)
  simpa only [encoded_minima, MeasureProb, Finset.sum_singleton, projectorSuccess] using hl

/-- The structured driver attains the requested probability at a single
runtime scale where the projector driver fails, even at energy `E = n`. -/
theorem driver_comparison {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ A : ℝ, 0 < A ∧
      (∀ n : ℕ, 0 < n →
        1 - δ ≤ BornProb (run n (A * Real.sqrt n) (A * Real.sqrt n)) (ZeroStr n)) ∧
      Tendsto (fun n => projectorSuccess n n (A * Real.sqrt n)) atTop (𝓝 0) := by
  obtain ⟨A, ha, hA⟩ := square_root_success hδ hδ'
  refine ⟨A, ha, fun n hn => hA n hn _ le_rfl, ?_⟩
  exact projector_vanishes (E := fun n => n) (B := 1) ha
    (Eventually.of_forall fun n => ⟨Nat.cast_nonneg _, by simp⟩)

private theorem local_driver_upper (n : ℕ) :
    ‖weightedDriver (n := n) (fun _ => 1)‖ ≤ (n : ℝ) := by
  have h (i : Fin n) : ‖wireGate n i IndependentBit.fieldBit‖ ≤ 1 := by
    have hs := Matrix.l2_opNorm_conjTranspose_mul_self (wireGate n i IndependentBit.fieldBit)
    rw [wireGate_conjTranspose, IndependentBit.field_projection.1.eq, wireGate_mul,
      IndependentBit.field_projection.2] at hs
    nlinarith
  simp only [weightedDriver, Complex.ofReal_one, one_smul]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq (by simp))

private theorem maximal_energy (n : ℕ) :
    weightedDriver (n := n) (fun _ => 1) *ᵥ productState n Minus =
      (n : ℂ) • productState n Minus := by
  have hs : IndependentBit.fieldBit *ᵥ Minus = Minus := by
    funext b
    cases b <;> simp [IndependentBit.fieldBit, Matrix.mulVec, dotProduct, PauliX, permMatrix,
      Minus, Hadamard, Matrix.one_apply] <;> ring
  have h (i : Fin n) :
      wireGate n i IndependentBit.fieldBit *ᵥ productState n Minus = productState n Minus := by
    funext x
    rw [wire_product, hs]
    exact Finset.prod_erase_mul _ (fun j => Minus (x j)) (Finset.mem_univ i)
  simp [weightedDriver, Matrix.sum_mulVec, h, Nat.cast_smul_eq_nsmul]

private theorem local_driver_norm (n : ℕ) :
    ‖weightedDriver (n := n) (fun _ => 1)‖ = (n : ℝ) := by
  refine le_antisymm (local_driver_upper n) ?_
  let v := (EuclideanSpace.equiv (Reg n) ℂ).symm (productState n Minus)
  have hv : 0 < ‖v‖ := by
    refine norm_pos_iff.mpr fun he => ?_
    have h := congrFun (congrArg (EuclideanSpace.equiv (Reg n) ℂ) he) (ZeroStr n)
    have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
    simp [v, productState, Minus, Hadamard, ZeroStr, hp.ne'] at h
  apply le_of_mul_le_mul_right _ hv
  have h := Matrix.l2_opNorm_mulVec (weightedDriver (n := n) (fun _ => 1)) v
  change ‖(EuclideanSpace.equiv (Reg n) ℂ).symm
    (weightedDriver (n := n) (fun _ => 1) *ᵥ productState n Minus)‖ ≤ _ at h
  rwa [maximal_energy, map_smul, norm_smul, Complex.norm_natCast] at h

/-- At energy `n` both initial drivers have exactly the same operator
norm. The success comparison holds at this common energy scale. -/
theorem matched_driver_norms (n : ℕ) :
    ‖weightedDriver (n := n) (fun _ => 1)‖ = (n:ℝ) ∧
    ‖(n:ℂ) • uniformPenalty (2^n)‖ = (n:ℝ) := by
  refine ⟨local_driver_norm n, ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  have hN : 1 < 2^n := one_lt_pow₀ (by decide : (1:ℕ) < 2) hn
  have hp := isOrthogonalProjector_outerProduct
    (normalized_uniform (I := Fin (2^n)) Fintype.card_pos)
  have hne : uniformPenalty (2^n) ≠ 0 := by
    intro he
    have h := uniformPenalty_rank (2^n)
    rw [he, Matrix.rank_zero] at h
    omega
  have he := Matrix.l2_opNorm_conjTranspose_mul_self (uniformPenalty (2^n))
  have hs : (uniformPenalty (2^n))ᴴ * uniformPenalty (2^n) = uniformPenalty (2^n) := by
    rw [uniformPenalty, (isHermitian_one.sub hp.2).eq, sub_mul, one_mul, mul_sub, mul_one,
      hp.1, sub_self, sub_zero]
  rw [hs] at he
  have he' : ‖uniformPenalty (2^n)‖ = 1 := by
    nlinarith [norm_pos_iff.mpr hne]
  rw [norm_smul, Complex.norm_natCast, he', mul_one]

end Qatlib.Papers.AdiabaticFail05.MainResults.IndependentRegister
