/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.TreePhase
public import Qatlib.Papers.RiemannQITE25.MainResults.MeasuredCost

@[expose] public section

/-!
# Dependence of the reference phase cost on the reduction order

Allow every binary reduction to a single fresh flag. Before any gate
fusion, with the three-CNOT forward template and measured erasure of
each join, neither changing the pairing nor changing the evaluation
order changes the mean cost. We also count the coherent inverse and
compare the two terms of the measured cost to arXiv:2504.01065v1,
Section 3.1 and footnote 3. Other templates and compiler rewrites are
outside the claim.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.TreeCost

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
open Qatlib.Papers.RiemannQITE25.MainResults.BinaryReduction
open Qatlib.Papers.RiemannQITE25.MainResults.TreeFlags
open Qatlib.Papers.RiemannQITE25.MainResults.TreePhase
open Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase
open Qatlib.Papers.RiemannQITE25.MainResults.Word

variable {n : ℕ} (s : Schedule n)

/-- All the fixed gates, the phase and the conditional corrections are legal. -/
theorem legality (r : ℝ) :
    reflectionLegal (prefixWord s r) ∧ reflectionLegal (coherent s r) ∧
    ∀ b, reflectionLegal (corrections s.ops b ++ reflectionDataFlips n) := by
  have hf : reflectionLegal (reflectionDataFlips n) := reflectionFlipPrefix_legal n n
  have hm : reflectionLegal ([.inl (s.root, Rz r)] : List (ReflectionGate (n + (n - 1)))) := by
    intro g hg
    rw [List.mem_singleton] at hg
    subst g
    exact rz_unitary r
  obtain ⟨ha,hb⟩ := TreeFlags.legal s.reduces
  have hp : reflectionLegal (prefixWord s r) := by
    simp only [prefixWord, reflectionLegal_append]
    exact ⟨⟨hf,ha⟩,hm⟩
  simp only [coherent, reflectionLegal_append]
  exact ⟨hp, ⟨⟨hp, reflectionAdjoint_legal _ ha⟩, hf⟩, fun b => ⟨hb b,hf⟩⟩

/-- Forward and fully coherent exact counts, including the root. -/
theorem fixed_cost (r : ℝ) :
    cnots (prefixWord s r) = 3 * (n - 1) ∧
    cnots (coherent s r) = 6 * (n - 1) := by
  have hf : cnots (reflectionDataFlips n) = 0 := flips_cnots n n
  have hm : cnots ([.inl (s.root, Rz r)] : List (ReflectionGate (n + (n - 1)))) = 0 := rfl
  simp only [coherent, prefixWord, cnots_append, hf, hm, cnots_adjoint, forward_cost,
    merge_count, zero_add, add_zero]
  exact ⟨trivial, by omega⟩

/-- The Born probability of an entire measurement record. -/
def mass (r : ℝ) (ψ : QState (Reg n)) (b : Reg s.ops.length) : ℝ :=
  ∑ y, ‖measured s r b ψ y‖ ^ 2

variable (r : ℝ) {ψ : QState (Reg n)} (hψ : Normalized ψ)

include hψ in
/-- All records have the same mass for every normalized input. -/
theorem uniform (b : Reg s.ops.length) : mass s r ψ b = ((2 : ℝ) ^ s.ops.length)⁻¹ := by
  have hu : Normalized (reflectionEmbed n (ApplyGate (referenceMatrix n r) ψ)) := by
    rw [reflectionEmbed_tensor]
    exact BornBridge.normalized_relabelState _ (normalized_tensorState
      (normalized_applyGate (pulse (reference_hermitian (zeroAddress n)) r).property hψ)
      (normalized_ket _))
  unfold Normalized at hu
  simp only [mass, measured_exact, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum,
    hu, mul_one, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow]

include hψ in
/-- The execution records are exhaustive. -/
theorem total_mass : ∑ b, mass s r ψ b = 1 := by
  simp only [uniform s r hψ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Reg]

private def flip (k : ℕ) : Reg k ≃ Reg k where
  toFun b i := !(b i)
  invFun b i := !(b i)
  left_inv b := by funext i; simp
  right_inv b := by funext i; simp

include hψ in
/-- Each individual measurement selects a correction with probability one half.
This includes the measured flag which received the phase gate. -/
theorem fair (i : Fin s.ops.length) :
    ∑ b, mass s r ψ b * (if b i then 1 else 0) = 1 / 2 := by
  let e := flip s.ops.length
  let f (b : Reg s.ops.length) := mass s r ψ b * (if b i then 1 else 0)
  have hs (b : Reg s.ops.length) : f b + f (e b) = mass s r ψ b := by
    cases h : b i <;> simp [f, e, flip, h, uniform s r hψ]
  have h : (∑ b, f b) + ∑ b, f (e b) = 1 := by
    rw [← Finset.sum_add_distrib]
    simp only [hs, total_mass s r hψ]
  rw [Equiv.sum_comp] at h
  change (∑ b, f b) = _
  linarith

include hψ in
/-- Under literal feed-forward the entire correction contribution is
half the number of binary joins, for every tree shape. -/
theorem mean_feedback :
    ∑ b, mass s r ψ b * (cnots (corrections s.ops b) : ℝ) = s.ops.length / 2 := by
  let e := flip s.ops.length
  let f (b : Reg s.ops.length) := mass s r ψ b * (cnots (corrections s.ops b) : ℝ)
  have hs (b : Reg s.ops.length) : f b + f (e b) = mass s r ψ b * s.ops.length := by
    have hp : mass s r ψ (e b) = mass s r ψ b := by simp only [uniform s r hψ]
    have hc : cnots (corrections s.ops b) + cnots (corrections s.ops (e b)) =
        s.ops.length := complementary s.ops b
    simp only [f, hp, ← mul_add, ← Nat.cast_add, hc]
  have ht : (∑ b, f b) + ∑ b, f (e b) = s.ops.length := by
    rw [← Finset.sum_add_distrib]
    simp only [hs, ← Finset.sum_mul, total_mass s r hψ, one_mul]
  rw [Equiv.sum_comp] at ht
  change (∑ b, f b) = _
  linarith

/-- Mean of the separately executed unconditional and conditional gates. -/
def expected (ψ : QState (Reg n)) : ℝ :=
  ∑ b, mass s r ψ b *
    ((cnots (prefixWord s r) + cnots (corrections s.ops b ++ reflectionDataFlips n) : ℕ) : ℝ)

include hψ in
/-- The count `7(n-1)/2` for every supported binary schedule, before fusion. -/
theorem average (hn : 1 ≤ n) :
    expected s r ψ = 7 * ((n : ℝ) - 1) / 2 := by
  have hf : cnots (reflectionDataFlips n) = 0 := flips_cnots n n
  simp only [expected, cnots_append, hf, add_zero, (fixed_cost s r).1,
    Nat.cast_add, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    total_mass s r hψ, mean_feedback s r hψ, merge_count, Nat.cast_mul, Nat.cast_sub hn]
  norm_num
  ring

include hψ in
/-- The original total is half a gate below the tree cost, while the
correction term in the footnote is half a gate above its actual mean. -/
theorem compare_printed (hn : 2 ≤ n) :
    expected s r ψ = (GateCount.dbqiteEntanglingCount n true : ℝ) + 1 / 2 ∧
    (∑ b, mass s r ψ b * (cnots (corrections s.ops b) : ℝ)) + 1 / 2 = (n : ℝ) / 2 := by
  rw [average s r hψ (by omega), GateCount.dbqite_entangling_count_midCircuit n hn,
    mean_feedback s r hψ, merge_count, Nat.cast_sub (by omega)]
  norm_num
  constructor <;> ring

end Qatlib.Papers.RiemannQITE25.MainResults.TreeCost
