/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.Reduction.OracleTwirling
public import Qatlib.Foundations.Math.Algebra.FiniteGroups.HiddenCosets.OracleFibers
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coset projection tests for finite groups

For [Lomont2004], Lemma 5.39, the coset test is a self-adjoint idempotent.
Its all-accept probability on independent oracle coset registers is the
power of the relative subgroup density. The proof uses right cosets
`H * p`, so the oracle promise is `f p = f q ↔ q * p⁻¹ ∈ H`.
Inverting the group-register index changes this to the left-coset convention.
The test applies without commutativity or normality. The sequential readout
of all group elements from the same registers is a separate step.

[Fixed source](https://arxiv.org/abs/quant-ph/0411037v1).
-/

noncomputable section

open Matrix
open scoped BigOperators Classical Kronecker

universe u

namespace Qatlib.Papers.HiddenSubgrp04.MainResults

open Qatlib.Concepts.HspRecovery.ReductionCore

variable {G : Type u} [Group G] [Fintype G]

/-- The group-register marginal after evaluating the oracle on a uniform input and discarding
its output register. Oracle labels contribute exactly when they agree. -/
def oracleCosetMarginal {X : Type*} [DecidableEq X] (f : G → X) : Matrix G G ℂ :=
  fun p q => if f p = f q then (Fintype.card G : ℂ)⁻¹ else 0

/-- Joint amplitudes after one basis-label evaluation on a uniform group register. -/
def cosetQueryAmplitude {X : Type*} [DecidableEq X] (f : G → X) (p : G) (y : X) : ℂ :=
  if y = f p then ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) else 0

omit [Group G] in
/-- Discarding the evaluated label gives exactly the matrix of the coset-register marginal. -/
theorem trace_out_coset_label {X : Type*} [Fintype X] [DecidableEq X] (f : G → X)
    (p q : G) :
    (∑ y : X, cosetQueryAmplitude f p y * star (cosetQueryAmplitude f q y)) =
      oracleCosetMarginal f p q := by
  rw [Finset.sum_eq_single (f p)]
  · by_cases h : f p = f q
    · simp only [cosetQueryAmplitude, oracleCosetMarginal, h, ite_true,
        Complex.star_def, Complex.conj_ofReal, ← pow_two]
      rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_inv, Complex.ofReal_natCast]
    · simp [cosetQueryAmplitude, oracleCosetMarginal, h]
  · intro y _ hy
    simp [cosetQueryAmplitude, hy]
  · simp

/-- The matrix of the projection onto states constant on each right coset of `K`. -/
def cosetTest (K : Subgroup G) [Fintype K] : Matrix G G ℂ := by
  classical
  exact fun p q => if q * p⁻¹ ∈ K then (Fintype.card K : ℂ)⁻¹ else 0

omit [Fintype G] in
/-- Reversing a coset relation inverts the group element tested for membership. -/
private theorem reverse_coset (K : Subgroup G) (p q : G) :
    p * q⁻¹ ∈ K ↔ q * p⁻¹ ∈ K := by
  simpa using (K.inv_mem_iff (x := p * q⁻¹)).symm

/-- Each right coset has the same sum of a constant as the subgroup itself. -/
private theorem coset_sum (K : Subgroup G) [Fintype K] (p : G) (c : ℂ) :
    (∑ q : G, if q * p⁻¹ ∈ K then c else 0) = (Fintype.card K : ℂ) * c := by
  classical
  calc
    _ = ∑ a : G, if a ∈ K then c else 0 := by
      symm
      apply Fintype.sum_equiv (Equiv.mulRight p)
      intro a
      simp
    _ = _ := by rw [← Finset.sum_filter]; simp [Fintype.card_subtype]

/-- The coset test is self-adjoint and idempotent. -/
theorem coset_test_projection (K : Subgroup G) [Fintype K] :
    (cosetTest K)ᴴ = cosetTest K ∧ cosetTest K * cosetTest K = cosetTest K := by
  classical
  constructor
  · ext p q
    simp only [cosetTest, conjTranspose_apply, reverse_coset K p q]
    split_ifs <;> simp
  · ext p q
    rw [Matrix.mul_apply]
    change (∑ x : G, (if x * p⁻¹ ∈ K then (Fintype.card K : ℂ)⁻¹ else 0) *
        (if q * x⁻¹ ∈ K then (Fintype.card K : ℂ)⁻¹ else 0)) =
      if q * p⁻¹ ∈ K then (Fintype.card K : ℂ)⁻¹ else 0
    have hmul (x : G) : q * x⁻¹ * (x * p⁻¹) = q * p⁻¹ := by simp [mul_assoc]
    have hmul' (x : G) : q * p⁻¹ * (x * p⁻¹)⁻¹ = q * x⁻¹ := by simp [mul_assoc]
    by_cases hpq : q * p⁻¹ ∈ K
    · simp only [hpq, ite_true]
      calc
        _ = ∑ x : G, if x * p⁻¹ ∈ K then
            (Fintype.card K : ℂ)⁻¹ * (Fintype.card K : ℂ)⁻¹ else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x * p⁻¹ ∈ K
          · have hqx := K.mul_mem hpq (K.inv_mem hx)
            rw [hmul'] at hqx
            simp [hx, hqx]
          · simp [hx]
        _ = _ := by
          rw [coset_sum]
          have : Nonempty K := ⟨1⟩
          have hk : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
    · simp only [hpq, ite_false]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : x * p⁻¹ ∈ K
      · have hqx : q * x⁻¹ ∉ K := fun hw => hpq (by simpa only [hmul x] using K.mul_mem hw hx)
        simp [hqx]
      · simp [hx]

/-- A coset-separating oracle yields the uniform mixed coset state after its label is ignored. -/
theorem oracle_coset_marginal_eq {X : Type*} [DecidableEq X] (f : G → X) (H : Subgroup G)
    (hf : ∀ p q, f p = f q ↔ q * p⁻¹ ∈ H) :
    oracleCosetMarginal f = sourceCosetDensity G H := by
  classical
  ext p q
  simp [oracleCosetMarginal, sourceCosetDensity, hf]

/-- The acceptance trace of a coset test equals the fraction of the tested subgroup lying
inside the hidden subgroup. -/
theorem coset_test_trace (H K : Subgroup G) [Fintype K] [Fintype ↥(H ⊓ K)] :
    (cosetTest K * sourceCosetDensity G H).trace =
      (Fintype.card ↥(H ⊓ K) : ℂ) / (Fintype.card K : ℂ) := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hdiag (p : G) :
      (∑ q : G, cosetTest K p q * sourceCosetDensity G H q p) =
      (Fintype.card ↥(H ⊓ K) : ℂ) *
        ((Fintype.card K : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) := by
    rw [← coset_sum (H ⊓ K) p]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hH : q * p⁻¹ ∈ H <;> by_cases hK : q * p⁻¹ ∈ K <;>
      simp [cosetTest, sourceCosetDensity, reverse_coset H p q, hH, hK, Subgroup.mem_inf]
  simp_rw [hdiag]
  have : Nonempty G := ⟨1⟩
  have hg : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
  field_simp

/-- Index type for a tensor product of `m` independently prepared group registers. -/
def CosetRegisters (G : Type u) : ℕ → Type u
  | 0 => ULift.{u} Unit
  | m + 1 => G × CosetRegisters G m

instance (m : ℕ) : Fintype (CosetRegisters G m) := by
  induction m with
  | zero =>
    change Fintype (ULift Unit)
    infer_instance
  | succ m ih =>
    letI := ih
    change Fintype (G × CosetRegisters G m)
    infer_instance

/-- Tensor power, used for the joint state and the all-accept measurement effect. -/
def cosetTensor (A : Matrix G G ℂ) :
    (m : ℕ) → Matrix (CosetRegisters G m) (CosetRegisters G m) ℂ
  | 0 => fun _ _ => 1
  | m + 1 => A ⊗ₖ cosetTensor A m

omit [Group G] in
/-- The acceptance trace for repeated independent registers is an actual tensor-power trace. -/
theorem coset_tensor_trace (A B : Matrix G G ℂ) (m : ℕ) :
    (cosetTensor A m * cosetTensor B m).trace = (A * B).trace ^ m := by
  induction m with
  | zero =>
    change (∑ _i : ULift.{u} Unit, ∑ _j : ULift.{u} Unit, (1 : ℂ) * 1) = _
    simp
  | succ m ih =>
    change ((A ⊗ₖ cosetTensor A m) * (B ⊗ₖ cosetTensor B m)).trace = _
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, ih, pow_succ']

/-- On the registers of a coset-separating oracle, the all-accept trace is the relative subgroup
density raised to the number of registers. -/
theorem oracle_coset_test_trace {X : Type*} [DecidableEq X] (f : G → X)
    (H K : Subgroup G) [Fintype K] [Fintype ↥(H ⊓ K)]
    (hf : ∀ p q, f p = f q ↔ q * p⁻¹ ∈ H) (m : ℕ) :
    (cosetTensor (cosetTest K) m * cosetTensor (oracleCosetMarginal f) m).trace =
      ((Fintype.card ↥(H ⊓ K) : ℂ) / (Fintype.card K : ℂ)) ^ m := by
  rw [coset_tensor_trace, oracle_coset_marginal_eq f H hf, coset_test_trace]

/-- For a subgroup contained in the hidden subgroup, the all-accept trace is one.
For every other tested subgroup its real part is at most `(1/2)^m`. -/
theorem oracle_coset_test_acceptance {X : Type*} [DecidableEq X] (f : G → X)
    (H K : Subgroup G) [Fintype K] [Fintype ↥(H ⊓ K)]
    (hf : ∀ p q, f p = f q ↔ q * p⁻¹ ∈ H) (m : ℕ) :
    let p := (cosetTensor (cosetTest K) m * cosetTensor (oracleCosetMarginal f) m).trace.re
    (K ≤ H → p = 1) ∧ (¬ K ≤ H → p ≤ (1 / 2 : ℝ)^m) := by
  dsimp only
  rw [oracle_coset_test_trace f H K hf m]
  have : Nonempty K := ⟨1⟩
  have hk : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hcast : (((Fintype.card ↥(H ⊓ K) : ℝ) / (Fintype.card K : ℝ) : ℝ) : ℂ) =
      (Fintype.card ↥(H ⊓ K) : ℂ) / (Fintype.card K : ℂ) := by push_cast; rfl
  rw [← hcast, ← Complex.ofReal_pow, Complex.ofReal_re]
  constructor
  · intro hle
    have hcard : Fintype.card ↥(H ⊓ K) = Fintype.card K := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, inf_eq_right.mpr hle]
    rw [hcard, div_self hk.ne', one_pow]
  · intro hle
    have hindex := H.relIndex_mul_card (K := K)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hindex
    have hi : 2 ≤ H.relIndex K := by
      have hne : H.relIndex K ≠ 1 := fun h => hle (Subgroup.relIndex_eq_one.mp h)
      have hpos : H.relIndex K ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hindex
        exact Fintype.card_ne_zero hindex.symm
      omega
    have hcard : 2 * Fintype.card ↥(H ⊓ K) ≤ Fintype.card K := by
      rw [← hindex]
      exact Nat.mul_le_mul_right _ hi
    have hcard' : (2 : ℝ) * Fintype.card ↥(H ⊓ K) ≤ Fintype.card K := by
      exact_mod_cast hcard
    apply pow_le_pow_left₀ (by positivity)
    apply (div_le_iff₀ hk).mpr
    linarith

/-- Inverting the group-register index of a left-coset oracle gives the same acceptance bound. -/
theorem left_coset_oracle_test_acceptance {X : Type*} [DecidableEq X] (f : G → X)
    (H K : Subgroup G) [Fintype K] [Fintype ↥(H ⊓ K)]
    (hf : Qatlib.Foundations.FiniteGroups.HiddenCosets.Hides H f) (m : ℕ) :
    let p := (cosetTensor (cosetTest K) m *
      cosetTensor (oracleCosetMarginal fun x => f x⁻¹) m).trace.re
    (K ≤ H → p = 1) ∧ (¬ K ≤ H → p ≤ (1 / 2 : ℝ)^m) :=
  oracle_coset_test_acceptance (fun x => f x⁻¹) H K (fun p q => by
    rw [hf, inv_inv, reverse_coset H p q]) m

end Qatlib.Papers.HiddenSubgrp04.MainResults
