/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Ensemble.Integral

@[expose] public section

/-!
# Half the mean envelope without a finite support restriction
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Ensemble

open Word Modes Profile Component Pair
open Real (pi sqrt sin cos)
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.GroverArbAmp98.MainResults.IntegerSpacing
open Qatlib.Papers.GroverArbAmp98.MainResults.EnsembleTrials (pairSuccess product_law)
open Qatlib.Papers.GroverArbAmp98.MainResults.TrialCost (expected)
open MeasureTheory
open Filter (Tendsto atTop)
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M L : Type} [Fintype M] [Fintype L] [DecidableEq M] [DecidableEq L]

/-- Integral form of the same-distribution argument. The second draw is
independent of the first. The input law may be continuous. -/
theorem law (p : Ω → ℕ → ℝ) (P : Ω → ℝ) (hp : ∀ n, Measurable (fun i => p i n))
    (hP : Measurable P) {d : ℝ} (hd : 0 < d) (hu : d < pi)
    (h : ∀ i, ∃ A D φ, Pair.signal d A D φ (p i) ∧ P i = A+D) (t : ℕ) :
    let q := trial μ p
    let u := chance d q t
    let B := ∫ i, P i ∂μ
    B/2 ≤ max (q t) (second d q t) ∧ max (q t) (second d q t) ≤ u ∧
      u ≤ 1 ∧ 1-u = (1-q t)*(1-second d q t) := by
  intro q u B
  choose A D φ hs he using h
  have ha (n : ℕ) : Integrable (fun i => p i n) μ :=
    integrable (hp n) (fun i => (Pair.interval (hs i) n).1)
  have hb : Integrable P μ := by
    apply integrable hP
    intro i
    rw [he]
    obtain ⟨ha,hb,hc,_⟩ := hs i
    exact ⟨by linarith,hc⟩
  obtain ⟨hi,hq⟩ := commute p ha d t
  have hf : q t ∈ Set.Icc (0:ℝ) 1 :=
    integral_range (ha t) (fun i => (Pair.interval (hs i) t).1)
  have hg : second d q t ∈ Set.Icc (0:ℝ) 1 := by
    unfold q
    rw [← hq]
    exact integral_range hi (fun i => mixed hd hu (hs i) t)
  obtain ⟨h₁,h₂,h₃⟩ := product_law hf hg
  refine ⟨?_,h₁,h₂,h₃⟩
  let c := firstChance (rate d)
  have hm : (∫ i, P i ∂μ) ≤
      ∫ i, 2*(c*p i t + (1-c)*second d (p i) t) ∂μ := by
    apply integral_mono hb ((((ha t).const_mul c).add (hi.const_mul (1-c))).const_mul 2)
    intro i
    change P i ≤ 2 * (c * p i t + _)
    have hh : c * p i t + (1-c)*second d (p i) t = A i := identity hd hu (hs i) t
    rw [he,hh]
    linarith only [(hs i).2.1]
  rw [integral_const_mul,integral_add ((ha t).const_mul c) (hi.const_mul (1-c)),
    integral_const_mul,integral_const_mul,hq] at hm
  change B ≤ 2 * (c*q t + (1-c)*second d q t) at hm
  obtain ⟨hc,hc'⟩ := first_mem (rate_range hd hu).1 (rate_range hd hu).2
  have hh := mul_le_mul_of_nonneg_left (le_max_left (q t) (second d q t)) hc
  have hx := mul_le_mul_of_nonneg_left (le_max_right (q t) (second d q t)) (sub_nonneg.mpr hc')
  dsimp only [c] at hm
  linarith only [hm,hh,hx]

end Qatlib.Papers.RecurGrover00.MainResults.Ensemble
