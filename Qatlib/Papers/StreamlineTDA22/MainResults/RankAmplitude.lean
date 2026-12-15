/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.PreparedReadout.PreparedAmplitudeEstimation
public import Qatlib.Papers.StreamlineTDA22.ProjectorWord.OverlapReadout
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Square-root readout of the projector event

[StreamlineTDA22], Theorem 3 uses the square root of the probability of
the all-zero block-encoding ancilla. The dependence of the BHMT error on
that probability gives a uniform inverse-query bound on its square root,
including when the probability vanishes.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators

namespace Qatlib.Papers.StreamlineTDA22.MainResults

/-- The probability error `2√a·t + t²` implies square-root amplitude
error at most `3t`, uniformly down to zero probability. -/
theorem root_readout {a z t : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (h : |z - a| ≤ 2 * Real.sqrt a * t + t ^ 2) :
    |Real.sqrt z - Real.sqrt a| ≤ 3 * t := by
  let r := Real.sqrt a
  let s := Real.sqrt z
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = a := Real.sq_sqrt ha
  have hs2 : s ^ 2 = z := Real.sq_sqrt hz
  rcases abs_le.mp h with ⟨hlo, hhi⟩
  have hupper : s ≤ r + t := by
    apply (sq_le_sq₀ hs (add_nonneg hr ht)).mp
    rw [hs2]
    change z - a ≤ 2 * r * t + t ^ 2 at hhi
    nlinarith
  have hlower : r ≤ s + 3 * t := by
    by_contra! hbad
    have hrpos : 0 < r := lt_of_le_of_lt (by positivity) hbad
    have hprod : (3 * t) * r < (r - s) * r :=
      mul_lt_mul_of_pos_right (by linarith) hrpos
    have hrem : 0 ≤ (r - s) * s := mul_nonneg (by linarith) hs
    have htr : t ^ 2 ≤ t * r := by
      exact (pow_two t).symm ▸ mul_le_mul_of_nonneg_left (by linarith) ht
    change -(2 * r * t + t ^ 2) ≤ z - a at hlo
    nlinarith
  change |s - r| ≤ 3 * t
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For the physically specified unitary preparation and the actual BHMT output
law, decoding the square root of the estimate succeeds to error `3π/M`
with probability at least `8/π²`. This is the amplitude interpolation used in
[StreamlineTDA22], Theorem 3. -/
theorem rank_ae_event {I : Type} [Fintype I] [DecidableEq I]
    (M : ℕ) (hM : 2 ≤ M) (A : Matrix I I ℂ) (j : I) (S : Finset I)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) :
    let a := MeasureProb (preparedAAState A j) S
    (∑ z ∈ Finset.univ.filter (fun z : Fin M =>
      |Real.sqrt (aeEstimate M z) - Real.sqrt a| ≤ 3 * (Real.pi / (M : ℝ))),
      (aeLaw M A j S hA hM).prob z) ≥ 8 / Real.pi ^ 2 := by
  classical
  let a := MeasureProb (preparedAAState A j) S
  have ha : 0 ≤ a := measureProb_nonneg _ _
  have ht : 0 ≤ Real.pi / (M : ℝ) := by positivity
  have hr : Real.sqrt (a * (1 - a)) ≤ Real.sqrt a :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
  have hscale :
      2 * Real.pi * Real.sqrt (a * (1 - a)) / (M : ℝ) + Real.pi ^ 2 / (M : ℝ) ^ 2 ≤
        2 * Real.sqrt a * (Real.pi / (M : ℝ)) + (Real.pi / (M : ℝ)) ^ 2 := by
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * Real.pi))
      (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    rw [div_pow]
    calc
      _ ≤ (2 * Real.pi * Real.sqrt a) / (M : ℝ) + Real.pi ^ 2 / (M : ℝ) ^ 2 :=
        add_le_add h le_rfl
      _ = _ := by ring
  apply (prepared_ae_bhmt_error_and_endpoints M hM A j S hA).1.trans
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => (aeLaw M A j S hA hM).nonneg z)
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact root_readout ha (by unfold aeEstimate; positivity) ht (hz.trans hscale)

/-- A finite phase estimation size meets the amplitude tolerance of
[StreamlineTDA22], Theorem 3 with a linear `α/δ` bound. -/
theorem rank_ae_steps {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    let M := max 2 ⌈6 * Real.pi * α / δ⌉₊
    2 ≤ M ∧ 3 * (Real.pi / (M : ℝ)) ≤ δ / (2 * α) ∧
      (M : ℝ) ≤ max 2 (6 * Real.pi * α / δ + 1) := by
  let x := 6 * Real.pi * α / δ
  let M := max 2 ⌈x⌉₊
  have hM : 2 ≤ M := le_max_left _ _
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hceil : x ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈x⌉₊)
  change 2 ≤ M ∧ 3 * (Real.pi / (M : ℝ)) ≤ δ / (2 * α) ∧ (M : ℝ) ≤ max 2 (x + 1)
  refine ⟨hM, ?_, ?_⟩
  · apply (le_div_iff₀ (by positivity : 0 < 2 * α)).mpr
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply (div_le_iff₀ hMpos).mpr
    have hb := (div_le_iff₀ hδ).mp hceil
    nlinarith
  · dsimp [M]
    rw [Nat.cast_max]
    exact max_le_max (by norm_num) (Nat.ceil_lt_add_one (by positivity : 0 ≤ x)).le

/-- The block corner and preparation errors of [StreamlineTDA22], Theorem 3
transport the actual BHMT measurement law to the projector amplitude.
The circuit has exactly `M-1` mark instructions, and the same output law
attains precision `δ` with probability at least `8/π²`. -/
theorem rank_ae_scaled {I : Type} [Fintype I] [DecidableEq I]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : ℕ) (hM : 2 ≤ M) (A : Matrix I I ℂ) (j : I) (S : Finset I)
    (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (P : Submodule ℂ E) [P.HasOrthogonalProjection] (T : E →L[ℂ] E) (ψ ψapprox : E)
    {α δ : ℝ} (hα : 0 < α)
    (hunit : ‖ψapprox‖ = 1) (hstate : ‖ψapprox - ψ‖ ≤ δ / 4)
    (hcorner : ‖(α : ℂ) • T - P.starProjection‖ ≤ δ / 4)
    (hmeasured : Real.sqrt (MeasureProb (preparedAAState A j) S) = ‖T ψapprox‖)
    (hprecision : 3 * (Real.pi / (M : ℝ)) ≤ δ / (2 * α)) :
    QueryCount (countedAECircuit M A j) = M - 1 ∧
      (∑ z ∈ Finset.univ.filter (fun z : Fin M =>
        |α * Real.sqrt (aeEstimate M z) - ‖P.starProjection ψ‖| ≤ δ),
        (aeLaw M A j S hA hM).prob z) ≥ 8 / Real.pi ^ 2 := by
  classical
  refine ⟨(prepared_ae_expanded_access_and_output M hM A j S hA).1, ?_⟩
  apply (rank_ae_event M hM A j S hA).trans
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => (aeLaw M A j S hA hM).nonneg z)
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  rw [hmeasured] at hz
  exact Qatlib.Papers.StreamlineTDA22.scaled_amplitude_error_le P T ψ ψapprox α δ
    (Real.sqrt (aeEstimate M z)) hα hunit hstate hcorner (hz.trans hprecision)

end Qatlib.Papers.StreamlineTDA22.MainResults
