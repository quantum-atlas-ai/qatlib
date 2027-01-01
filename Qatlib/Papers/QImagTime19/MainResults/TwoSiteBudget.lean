/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.TwoSiteReadout
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The literal support budgets in the QITE theorems

Consider the hypotheses of arXiv:1901.07653v3, pp. 7–9, on two
adjacent sites, with one term and one step. Both ideal states are
products and satisfy Equation (24) with C = 1/100. At tolerance
one millionth both printed real support sizes are strictly between
zero and one. Even rounding up, a single operation on this many sites
cannot meet either error target. The example concerns the literal
ceilings. It does not refute asymptotic bounds with larger constants,
or a support formula that always includes the original term.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.TwoSiteBudget

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LatticeSupport (MarginalsWithin)
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep
open Qatlib.Papers.QImagTime19.MainResults.TwoSiteTerm
open Qatlib.Papers.QImagTime19.MainResults.TwoSiteTrajectory
open Qatlib.Papers.QImagTime19.MainResults.TwoSiteReadout

/-- A positive upper bound on the correlation length of both states. -/
def lengthBound : ℝ := 1/100

/-- A fixed positive error tolerance. -/
def tolerance : ℝ := 1/1000000

private theorem log_range {x : ℝ} (hx : 1 < x) (hy : x ≤ 4000000) :
    0 < Real.log x ∧ Real.log x < 25 := by
  have h : (2 : ℝ) ^ 25 ≤ (Real.exp 1) ^ 25 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have he : Real.exp 25 = (Real.exp 1) ^ 25 := by
    rw [← Real.exp_nat_mul]; norm_num
  refine ⟨Real.log_pos hx, (Real.log_lt_iff_lt_exp (by linarith)).mpr ?_⟩
  rw [he]
  linarith

private theorem ceil_one {x : ℝ} (hx : 0 < x) (hy : x < 1) : ⌈x⌉₊ = 1 := by
  have ha := Nat.ceil_pos.mpr hx
  have hb : ⌈x⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hy.le)
  omega

/-- Both real expressions in (25) and (37) are positive and smaller
than one, with the local accuracy requested on all singletons. -/
theorem real_sizes :
    0 < (2 : ℝ) * qiteDomainWidth lengthBound 1 1 tolerance ∧
    (2 : ℝ) * qiteDomainWidth lengthBound 1 1 tolerance < 1 ∧
    0 < (2 : ℝ) * theorem2DomainWidth lengthBound 1 1 1 tolerance ∧
    (2 : ℝ) * theorem2DomainWidth lengthBound 1 1 1 tolerance < 1 := by
  have lo : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hi : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : 0 < Real.log 32 ∧ Real.log 32 < 25 :=
    log_range (by norm_num) (by norm_num)
  have hg := log_range (x := 2 * Real.sqrt 2 * 1 * 1 / tolerance)
    (by unfold tolerance; linarith) (by unfold tolerance; linarith)
  have hl := log_range (x := 2 * Real.sqrt 2 * 1 * (1 + 1/100 * Real.log 32))
    (by nlinarith) (by nlinarith)
  have harg : 8 * (1 : ℝ) * lengthBound * (2 * lengthBound) ^ (1+1 : ℕ) / tolerance = 32 := by
    norm_num [lengthBound,tolerance]
  unfold qiteDomainWidth theorem2DomainWidth
  rw [Nat.cast_one, harg, pow_one]
  unfold lengthBound
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The actual natural-number budgets in the public model both equal one. -/
theorem ceilings :
    qiteQubitCount 2 lengthBound 1 1 1 tolerance = 1 ∧
    theorem2QubitCount 2 lengthBound 1 1 1 tolerance = 1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := real_sizes
  simp only [qiteQubitCount, theorem2QubitCount, Nat.cast_ofNat, pow_one]
  exact ⟨ceil_one h₁ h₂, ceil_one h₃ h₄⟩

/-- The physical hypotheses concern the actual two-site generator,
its input, all its Trotter states, and the positive parameters. -/
theorem assumptions :
    term.IsHermitian ∧ ‖term‖ ≤ 1 ∧ Supported Finset.univ term ∧
    ProductClustering.Product initial ∧ ‖initial‖ = 1 ∧ 0 < beta ∧ 2 * beta ≤ 1 ∧
    0 < lengthBound ∧ 0 < tolerance ∧
    ∀ s ≤ 1, Clustering line lengthBound (path s) :=
  ⟨hermitian, bounded, support, endpoints.1, initial_norm, beta_small.1, beta_small.2,
    by norm_num [lengthBound], by norm_num [tolerance], all_steps _⟩

/-- Failure of the literal width of Theorem 1 on the one-step trajectory. -/
theorem global_counterexample (U : ℕ → Matrix Register Register ℂ)
    (S : Finset (Fin 2)) (hs : S.card ≤ qiteQubitCount 2 lengthBound 1 1 1 tolerance)
    (hu : LocalUnitary (splitSites S) (U 0)) :
    tolerance < ‖path 1 - qiteSeq U initial 1‖ := by
  rw [ceilings.1] at hs
  exact lt_of_lt_of_le (by norm_num [tolerance]) (omitted hs hu).1

/-- Failure of the literal width of Theorem 2 for any connectivity
notion in which both individual sites are connected. The test selects
a singleton only after the gate and its support have been fixed. -/
theorem local_counterexample (connected : Finset (Fin 2) → Prop)
    (hconn : ∀ i : Fin 2, connected {i}) (U : ℕ → Matrix Register Register ℂ)
    (S : Finset (Fin 2)) (hs : S.card ≤ theorem2QubitCount 2 lengthBound 1 1 1 tolerance)
    (hu : LocalUnitary (splitSites S) (U 0)) :
    ¬ MarginalsWithin connected (path 1) (qiteSeq U initial 1) 1 tolerance := by
  rw [ceilings.2] at hs
  obtain ⟨i,hi⟩ := (omitted hs hu).2
  intro h
  exact not_lt_of_ge (h {i} (hconn i) (by simp))
    (lt_of_lt_of_le (by norm_num [tolerance]) hi)

end Qatlib.Papers.QImagTime19.MainResults.TwoSiteBudget
