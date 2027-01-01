/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution

@[expose] public section

/-!
# Trace norm control on actual regions of a lattice

We transfer a global vector error to every physical region, and
bound the gap between any two local unitary test expectations
by the trace norm on the selected sites. These are the two
directions needed for the global and local accuracy questions
in arXiv:1901.07653v3, Equations (26) and (38).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.MarginalControl

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LatticeSupport

variable {N : ℕ}

/-- Test a pair of possibly subnormalized vectors against a contraction. -/
theorem subnormalized {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ φ : State ι}
    (hψ : ‖ψ‖ ≤ 1) (hφ : ‖φ‖ ≤ 1) {A : Matrix ι ι ℂ} (ha : ‖A‖ ≤ 1) :
    ‖inner ℂ ψ (act A ψ) - inner ℂ φ (act A φ)‖ ≤ 2 * ‖ψ - φ‖ := by
  have bound (x : State ι) : ‖act A x‖ ≤ ‖x‖ :=
    (Matrix.l2_opNorm_mulVec A x).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  have h : inner ℂ ψ (act A ψ) - inner ℂ φ (act A φ) =
      inner ℂ (ψ - φ) (act A ψ) + inner ℂ φ (act A (ψ - φ)) := by
    rw [act_sub, inner_sub_right, inner_sub_left]
    ring
  rw [h, two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      ((bound ψ).trans hψ)))
    ((norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hφ).trans (bound _))))

/-- The elementary two-vector estimate for a contractive observable. -/
theorem expectation {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ φ : State ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {A : Matrix ι ι ℂ} (ha : ‖A‖ ≤ 1) :
    ‖inner ℂ ψ (act A ψ) - inner ℂ φ (act A φ)‖ ≤ 2 * ‖ψ - φ‖ := by
  exact subnormalized hψ.le hφ.le ha

/-- On any fixed coordinate split, discarding the updated factor gives
trace norm error at most twice the vector error. -/
theorem outside_le {ι E D : Type} [Fintype ι] [Fintype E] [Fintype D]
    [DecidableEq ι] [DecidableEq E] [DecidableEq D] [Nonempty ι]
    (e : ι ≃ E × D) {ψ φ : State ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    traceDist (FilterIdentity.marginal e ψ) (FilterIdentity.marginal e φ) ≤
      2 * ‖ψ - φ‖ := by
  apply OutsideTest.test_bound
  intro A _ _ ha
  rw [Matrix.mul_sub, Matrix.trace_sub, FilterIdentity.test, FilterIdentity.test]
  exact expectation hψ hφ ha

/-- No geometric hypothesis is needed to keep a specified subset of the wires. -/
theorem region_le (S : Finset (Fin N)) {ψ φ : State (Bits N)}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    traceDist (marginal S ψ) (marginal S φ) ≤ 2 * ‖ψ - φ‖ := by
  rw [marginal_eq, marginal_eq]
  exact outside_le ((splitSites S).trans (Equiv.prodComm _ _)) hψ hφ

/-- A unitary measurement statistic on the retained wires gives a lower
bound on their full trace distance. -/
theorem region_ge (S : Finset (Fin N)) (ψ φ : State (Bits N))
    {A : Matrix (S → Bool) (S → Bool) ℂ} (hA : A ∈ Matrix.unitaryGroup (S → Bool) ℂ) :
    ‖inner ℂ ψ (act (lift (splitSites S) A) ψ) - inner ℂ φ (act (lift (splitSites S) A) φ)‖ ≤
      traceDist (marginal S ψ) (marginal S φ) := by
  have ht (x : State (Bits N)) :
      (A * marginal S x).trace = inner ℂ x (act (lift (splitSites S) A) x) := by
    rw [marginal_eq]
    exact FilterIdentity.test ((splitSites S).trans (Equiv.prodComm _ _)) A x
  let X := marginal S ψ - marginal S φ
  rw [← ht, ← ht, ← Matrix.trace_sub, ← Matrix.mul_sub,
    traceDist, RegisterAlignment.same_norm]
  refine (Matrix.abs_trace_le_traceNorm (A * X)).trans ?_
  refine (Matrix.traceNorm_mul_le_opNorm_traceNorm A X).trans ?_
  rw [CStarRing.norm_of_mem_unitary hA, one_mul]

/-- A common global approximation controls all regions simultaneously. -/
theorem simultaneous (connected : Finset (Fin N) → Prop) (s : ℕ)
    {ψ φ : State (Bits N)} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {ε : ℝ}
    (h : ‖ψ - φ‖ ≤ ε / 2) : MarginalsWithin connected ψ φ s ε := by
  intro S _ _
  exact (region_le S hψ hφ).trans (by linarith)

end Qatlib.Papers.QImagTime19.MainResults.MarginalControl
