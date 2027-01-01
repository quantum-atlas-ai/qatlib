/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Plateau
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real slope recovery from a compact test packet
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace PolynomialGauge
open DomainFlow.Gauge Polynomial
open scoped ContDiff
open UniformSpace (Completion)

/-- A fixed small positive constant phase acts nontrivially on
a nonzero packet. -/
theorem small_nonzero (b : ContDiffBump (0:ℝ)) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    0 < error (C r) (cutoff b) := by
  rw [constant_error]
  apply mul_pos _ (packet_pos b)
  apply norm_pos_iff.mpr
  intro hz
  have hi := congrArg Complex.im (sub_eq_zero.mp hz)
  have hs := Real.sin_pos_of_pos_of_lt_pi hr (by linarith [Real.two_le_pi])
  exact hs.ne' (by simpa [Complex.exp_im] using hi)

/-- An affine phase polynomial with small error on a test
packet has small real slope. Choosing the displacement after
the slope rules out arbitrarily large phase windings. -/
theorem linear_test (b : ContDiffBump (0:ℝ)) {δ : ℝ} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ P : ℝ[X], P.natDegree ≤ 1 →
      error P (cutoff b) < η → |P.coeff 1| < δ := by
  let r := min (δ*(b.rIn/2)) 1
  have hi := b.rIn_pos
  have hr : 0 < r := by unfold r; positivity
  have hn := small_nonzero (interior b) hr (min_le_right _ _)
  refine ⟨_,half_pos hn,fun P hp he => ?_⟩
  by_contra! hc
  let s := r / P.coeff 1
  have ha := hd.trans_le hc
  have h0 : P.coeff 1 ≠ 0 := abs_pos.mp ha
  have hs : |s| ≤ b.rIn/2 := by
    rw [show s = r/P.coeff 1 from rfl,abs_div,abs_of_pos hr,div_le_iff₀ ha,mul_comm]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hb := difference_error b P hs
  rw [difference_linear hp,show P.coeff 1*s = r by exact mul_div_cancel₀ _ h0] at hb
  linarith only [he,hb]

/-- Test a sequence of polynomial phases for convergence to the
identity in norm on a given smooth packet. -/
def Vanishes (p : ℕ → ℝ[X]) (b : ContDiffBump (0:ℝ)) :=
  Tendsto (fun j => error (p j) (cutoff b)) atTop (𝓝 0)

/-- Slope convergence for affine phases on a fixed interval. -/
theorem Vanishes.linear {p : ℕ → ℝ[X]} {b : ContDiffBump (0:ℝ)}
    (h : Vanishes p b) (hp : ∀ j, (p j).natDegree ≤ 1) :
    Tendsto (fun j => (p j).coeff 1) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨η,he,ht⟩ := linear_test b hd
  filter_upwards [Tendsto.eventually h (gt_mem_nhds he)] with j hj
  rw [Real.dist_eq,sub_zero]
  exact ht _ (hp j) hj

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
