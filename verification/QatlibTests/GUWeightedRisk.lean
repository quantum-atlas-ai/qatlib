/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SeqQsdJeong26.Consistency.HarmonicScope
public import Qatlib.Papers.SeqQsdJeong26.TrineExample.GraphScope

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.GUWeightedRisk
open Qatlib.Foundations.DecisionRisk.HarmonicError

/-- Complete original source contract for `weighted_cauchy`. -/
theorem weighted_cauchy {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairWeight a b * (x + y)^2 ≤ a*y^2+b*x^2 := by
  exact Qatlib.Foundations.DecisionRisk.HarmonicError.weighted_cauchy ha hb

/-- Complete original source contract for `weighted_remainder`. -/
theorem weighted_remainder {a b e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hf : 0 ≤ f) :
    4 * pairWeight a b * Real.sqrt e * Real.sqrt f ≤ a*e+b*f := by
  exact Qatlib.Foundations.DecisionRisk.HarmonicError.weighted_remainder ha hb he hf

/-- Complete original source contract for `three_decision_error`. -/
theorem three_decision_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : Fin 3 → Fin 3 → H) (q : Fin 3 → ℝ) {t : ℝ}
    (hq : ∀ i, 0 ≤ q i) (ht : 0 ≤ t)
    (hc : ∀ i, ‖v i i‖ ≤ 1)
    (h01 : ‖inner ℂ (v 0 0) (v 0 1) + inner ℂ (v 1 0) (v 1 1) +
      inner ℂ (v 2 0) (v 2 1)‖ = t)
    (h02 : ‖inner ℂ (v 0 0) (v 0 2) + inner ℂ (v 2 0) (v 2 2) +
      inner ℂ (v 1 0) (v 1 2)‖ = t)
    (h12 : ‖inner ℂ (v 1 1) (v 1 2) + inner ℂ (v 2 1) (v 2 2) +
      inner ℂ (v 0 1) (v 0 2)‖ = t) :
    t^2 * (pairWeight (q 0) (q 1) + pairWeight (q 0) (q 2) +
      pairWeight (q 1) (q 2)) ≤ (1+t)*decisionError v q := by
  exact Qatlib.Foundations.DecisionRisk.HarmonicError.three_decision_error v q hq ht hc h01 h02 h12

/-- Complete original source contract for `kraus_error_bound`. -/
theorem kraus_error_bound {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (M : KrausMeasurement H K) (ψ : Fin 3 → H) (q : Fin 3 → ℝ) {t : ℝ}
    (hq : ∀ i, 0 ≤ q i) (ht : 0 ≤ t) (hn : ∀ i, ‖ψ i‖ = 1)
    (ho : ∀ i j, i ≠ j → ‖inner ℂ (ψ i) (ψ j)‖ = t) :
    t^2*(pairWeight (q 0) (q 1)+pairWeight (q 0) (q 2)+pairWeight (q 1) (q 2)) ≤
      (1+t)*decisionError (fun k i => M.op k (ψ i)) q := by
  exact Qatlib.Foundations.DecisionRisk.HarmonicError.kraus_error_bound M ψ q hq ht hn ho

/-- Complete original source contract for `finite_first_copy_lower`. -/
theorem finite_first_copy_lower {ι U V H K : Type*} [Fintype ι]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A : ι → U →ₗ[ℝ] V) (hA : ∀ x, ∑ a, ‖A a x‖^2=‖x‖^2)
    (u v : U) (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : inner ℝ u v=0)
    (M : ι → KrausMeasurement H K) (ψ : Fin 3 → H) {t : ℝ}
    (ht : 0 ≤ t) (hn : ∀ i, ‖ψ i‖=1)
    (ho : ∀ i j, i ≠ j → ‖inner ℂ (ψ i) (ψ j)‖=t) :
    t^2/(4*(1+t)) ≤ ∑ a, decisionError (fun k i => (M a).op k (ψ i))
      (fun i => ‖A a (trineInput u v i)‖^2/3) := by
  exact Qatlib.Foundations.DecisionRisk.HarmonicError.finite_first_copy_lower A hA u v hu hv huv M ψ ht hn ho

/-- Complete original source contract for `complex_first_copy_lower`. -/
theorem complex_first_copy_lower {ι U V H K : Type*} [Fintype ι]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A : ι → U →ₗ[ℂ] V) (hA : ∀ x, ∑ a, ‖A a x‖^2=‖x‖^2)
    (u v : U) (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : inner ℂ u v=0)
    (M : ι → KrausMeasurement H K) (ψ : Fin 3 → H) {t : ℝ}
    (ht : 0 ≤ t) (hn : ∀ i, ‖ψ i‖=1)
    (ho : ∀ i j, i ≠ j → ‖inner ℂ (ψ i) (ψ j)‖=t) :
    letI : InnerProductSpace ℝ U := InnerProductSpace.complexToReal
    t^2/(4*(1+t)) ≤ ∑ a, decisionError (fun k i => (M a).op k (ψ i))
      (fun i => ‖A a (trineInput u v i)‖^2/3) := by
  exact Qatlib.Foundations.DecisionRisk.HarmonicError.complex_first_copy_lower A hA u v hu hv huv M ψ ht hn ho

end QatlibTests.GUWeightedRisk
