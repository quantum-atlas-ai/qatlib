/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.MeasuredPhase

@[expose] public section

/-!
# Expected CNOT count of a measured reference phase

For this implementation there are `n - 1` ANDs. All of them, including
the flag that carries the phase, are erased with recorded measurements.
For each erased AND the correction costs half a CNOT in expectation,
as in arXiv:2412.04554v2, Section V A.

The resulting mean is half a gate above the aggregate reported in
arXiv:2504.01065v1, Section 3.1. The paper does not specify a local
gate list for the last flag. The difference compares two cost models,
and does not exclude a different compilation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.MeasuredCost

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredLadder
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredPhase
open Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase

/-- The number of CNOTs charged on a given measurement record.
Measurement and reset each act on a single wire. -/
def branchCost (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (bits : Reg (n - 1)) : ℕ :=
  cnots (prefixProgram n hn r) + correctionCost n bits (n - 1) +
    cnots (reflectionDataFlips n)

/-- There are three unconditional CNOTs per flag, with the other CNOTs
exactly those selected by the measurement record. -/
theorem branch_cost (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (bits : Reg (n - 1)) :
    branchCost n hn r bits = 3 * (n - 1) + correctionCost n bits (n - 1) := by
  have hf : cnots (reflectionDataFlips n) = 0 := flips_cnots n n
  have hm : cnots ([.inl (lastFlag n hn, Rz r)] :
      List (ReflectionGate (n + (n - 1)))) = 0 := rfl
  simp only [branchCost, prefixProgram, cnots_append, hf, hm,
    (ladder_cost n (n - 1) le_rfl).1, zero_add, add_zero]

private def complement (m : ℕ) : Reg m ≃ Reg m where
  toFun v i := !(v i)
  invFun v i := !(v i)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp

/-- Every prefix of the flag register contributes one half of its length
in expectation, under the Born distribution proved for the circuit. -/
theorem mean_corrections (n : ℕ) (hn : 2 ≤ n) (r : ℝ) {ψ : QState (Reg n)}
    (hψ : Normalized ψ) (m : ℕ) (hm : m ≤ n - 1) :
    ∑ bits, branchMass n hn r ψ bits * (correctionCost n bits m : ℝ) = (m : ℝ) / 2 := by
  let p := branchMass n hn r ψ
  let e := complement (n - 1)
  let f (bits : Reg (n - 1)) := p bits * (correctionCost n bits m : ℝ)
  have hs (b : Reg (n - 1)) : f b + f (e b) = p b * m := by
    have hp : p (e b) = p b := by simp only [p, branch_mass n hn r hψ]
    have hc : correctionCost n b m + correctionCost n (e b) m = m :=
      complementary_cost n b m hm
    simp only [f, hp, ← mul_add, ← Nat.cast_add, hc]
  have ht : (∑ b, f b) + ∑ b, f (e b) = m := by
    rw [← Finset.sum_add_distrib]
    simp only [hs, ← Finset.sum_mul, p, mass_total n hn r hψ, one_mul]
  rw [Equiv.sum_comp] at ht
  change (∑ b, f b) = _
  linarith

/-- Actual expectation over all recorded outcomes. -/
def expected (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (ψ : QState (Reg n)) : ℝ :=
  ∑ bits, branchMass n hn r ψ bits * (branchCost n hn r bits : ℝ)

/-- With every flag measured, including the final flag, the mean CNOT
count for the whole reference pulse is `7(n-1)/2`. -/
theorem measured_cost (n : ℕ) (hn : 2 ≤ n) (r : ℝ) {ψ : QState (Reg n)}
    (hψ : Normalized ψ) :
    expected n hn r ψ = 7 * ((n : ℝ) - 1) / 2 := by
  simp only [expected, branch_cost, Nat.cast_add, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, mass_total n hn r hψ, mean_corrections n hn r hψ (n - 1) le_rfl]
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]
  norm_num
  ring

/-- Compare the proved mean to the old, explicitly conditional gate ledger.
The difference is exactly one half for every supported register size. -/
theorem ledger_gap (n : ℕ) (hn : 2 ≤ n) (r : ℝ) {ψ : QState (Reg n)}
    (hψ : Normalized ψ) :
    expected n hn r ψ = (GateCount.dbqiteEntanglingCount n true : ℝ) + 1 / 2 := by
  rw [measured_cost n hn r hψ, GateCount.dbqite_entangling_count_midCircuit n hn]
  norm_num
  ring

end Qatlib.Papers.RiemannQITE25.MainResults.MeasuredCost
