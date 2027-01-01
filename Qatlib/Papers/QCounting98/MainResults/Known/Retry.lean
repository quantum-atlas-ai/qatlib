/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Known.Trial
public import Qatlib.Papers.QCounting98.MainResults.Theorem2

@[expose] public section

/-!
# Restarting the measured amplified circuit with its actual Born failure probability
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Known

open Real (pi sqrt)
open Qatlib.Concepts.SearchStopping.KnownCount
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.BornMetrics.EventProbability

variable {I : Type} [Fintype I] [DecidableEq I] {θ : ℝ}

/-- Joint mass of the first successful attempt after `k` failures, returning label `y`.
Every failed call is charged as a complete attempt. -/
def first (A : Matrix I I ℂ) (j : I) (S : Finset I) (θ : ℝ) (k : ℕ) (y : I) : ℝ :=
  if y ∈ S then (1 - success A j S θ) ^ k *
    BornProb (Run (preparedMark S) (preparedAACircuit A j (groverIterations θ)) (Ket j)) y
  else 0

/-- Each accepted output lies in the marked set. -/
theorem first_marked (A : Matrix I I ℂ) (j : I) (S : Finset I) (θ : ℝ) (k : ℕ) (y : I)
    (h : 0 < first A j S θ k y) : y ∈ S := by
  by_contra hn
  simp [first, hn] at h

/-- Total first-success mass at one restart index. -/
theorem first_sum (A : Matrix I I ℂ) (j : I) (S : Finset I) (θ : ℝ) (k : ℕ) :
    (∑ y, first A j S θ k y) = (1 - success A j S θ) ^ k * success A j S θ := by
  unfold first
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  simp [success, MeasureProb]

/-- Successful termination and its expected total number of calls to `A` and `A⁻¹`,
derived from the same distribution on accepted labels. -/
theorem retry (A : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (S : Finset I) (hl : 0 < θ) (hu : θ ≤ pi / 2)
    (ha : MeasureProb (preparedAAState A j) S = Real.sin θ ^ 2) :
    let p := success A j S θ
    let n := preparedInputQueries (preparedAAWord j (groverIterations θ))
    (∀ k y, 0 ≤ first A j S θ k y) ∧
      HasSum (fun k => ∑ y, first A j S θ k y) 1 ∧
      HasSum (fun k => (∑ y, first A j S θ k y) * ((k+1 : ℕ) * n : ℕ)) ((n : ℝ) / p) := by
  intro p n
  obtain ⟨hb, hc, _⟩ := trial A hA j S hl hu ha
  have hp : 0 < p := by
    change 0 < success A j S θ
    linarith [(max_le_iff.mp hb).1, (max_le_iff.mp hb).2]
  let q := 1 - success A j S θ
  have hq : 0 ≤ q := sub_nonneg.mpr hc
  have hq' : q < 1 := sub_lt_self _ hp
  have hqp : 1 - q = p := by dsimp [p, q]; ring
  refine ⟨fun k y => ?_, ?_, ?_⟩
  · unfold first
    split
    · exact mul_nonneg (pow_nonneg hq k) (sq_nonneg _)
    exact le_rfl
  · have hs := (hasSum_geometric_of_lt_one hq hq').mul_right p
    rw [hqp, inv_mul_cancel₀ hp.ne'] at hs
    simp_rw [first_sum]
    exact hs
  · have hn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq]
    have hs := ((hasSum_coe_mul_geometric_of_norm_lt_one hn).add
      (hasSum_geometric_of_lt_one hq hq')).mul_right (p * n)
    have he : (q / (1 - q)^2 + (1 - q)⁻¹) * (p * n) = (n : ℝ) / p := by
      rw [hqp, show q = 1 - p by linarith]
      field_simp
      ring
    rw [he] at hs
    apply hs.congr_fun
    intro k
    rw [first_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    change q ^ k * p * (((k : ℝ) + 1) * n) = _
    ring

end Qatlib.Papers.QCounting98.MainResults.Known
