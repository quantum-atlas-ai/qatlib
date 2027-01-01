/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.DBIRotation
public import Qatlib.Papers.ImagDBrak24.MainResults.GeometricFidelity
public import Qatlib.Papers.ImagDBrak24.MainResults.SpectralEnergyBounds

@[expose] public section

/-!
# Exact QITE-DBI fidelity at the prescribed step

Theorem 13 of arXiv:2412.04554v2 uses a fixed time computed from
the original fidelity, with no assumption that the Hamiltonian
norm is at least one. The exact rotation formula gives the gain
directly. The resulting geometric rate includes the initial
infidelity and holds for all iteration indices starting at zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.DBIFidelity

open Filter
open scoped Topology
open Qatlib.Papers.ImagDBrak24.MainResults.DBIPlane
open Qatlib.Papers.ImagDBrak24.MainResults.DBIRotation

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {ψ : ι → ℂ} {lam : ι → ℝ} {L s Δ : ℝ} {z : ι}

omit [DecidableEq ι] in
/-- A division-free form of the estimate behind Equation (102), valid
also on an eigenstate. -/
theorem variance_le_energy (ψ : ι → ℂ) (hlam : ∀ i, lam i ∈ Set.Icc 0 L) :
    energyVariance lam ψ ≤ L * expectedEnergy lam ψ := by
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  rw [expectedEnergy, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq, ← mul_assoc L]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hlam i).2 (hlam i).1)
    (Complex.normSq_nonneg _)

/-- Every zero-energy coordinate gains the factor `1+sE` for the indicated
step range. No lower bound on its initial amplitude is needed here. -/
theorem fidelity_gain (hψ : IsState ψ) (hlam : ∀ i, lam i ∈ Set.Icc 0 L)
    (hz : lam z = 0) (hs : 0 ≤ s) (hsmall : s * L ≤ 1 / 4) :
    weight ψ z * (1 + s * expectedEnergy lam ψ) ≤ weight (dbiStep lam s ψ) z := by
  let E := expectedEnergy lam ψ
  let V := energyVariance lam ψ
  let x := s * Real.sqrt V
  have he : E ∈ Set.Icc (0 : ℝ) L := expectedEnergy_mem hψ hlam
  have hy : s * E ≤ 1 / 4 := (mul_le_mul_of_nonneg_left he.2 hs).trans hsmall
  have hx : x ^ 2 ≤ s * E / 4 := by
    rw [show x ^ 2 = s ^ 2 * V by
      rw [show x = s * Real.sqrt V from rfl, mul_pow, Real.sq_sqrt (energyVariance_nonneg lam hψ)]]
    have hv : V ≤ L * E := variance_le_energy ψ hlam
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg s),
      mul_le_mul_of_nonneg_right hsmall (mul_nonneg hs he.1)]
  have hc : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hf : 3 / 4 ≤ Real.sinc x := by linarith [sinc_error x]
  have ha : 1 + s * E / 2 ≤ Real.cos x + s * Real.sinc x * E := by
    linarith only [hx, hc, mul_le_mul_of_nonneg_left hf (mul_nonneg hs he.1), mul_nonneg hs he.1]
  have hb : 1 + s * E ≤ (Real.cos x + s * Real.sinc x * E) ^ 2 := by
    nlinarith only [ha, sq_nonneg (Real.cos x + s * Real.sinc x * E - 1)]
  rw [probability lam hψ s z]
  rw [hz, sub_zero, mul_comm (weight ψ z)]
  exact mul_le_mul_of_nonneg_right hb (weight_nonneg _ _)

/-- The actual sequence of frozen rotations, updating the generator after each step. -/
def run (lam : ι → ℝ) (s : ℝ) (ψ : ι → ℂ) : ℕ → ι → ℂ
  | 0 => ψ
  | k + 1 => dbiStep lam s (run lam s ψ k)

/-- The state remains normalized at every iteration. -/
theorem run_state (lam : ι → ℝ) (s : ℝ) (hψ : IsState ψ) (k : ℕ) :
    IsState (run lam s ψ k) := by
  induction k with
  | zero => exact hψ
  | succ k ih => exact step_normalized lam ih s

/-- Fixed step of Equation (106) for a spectral upper bound `L`. -/
def duration (L F : ℝ) : ℝ := Real.sqrt F / (4 * L)

/-- The contraction factor from the spectral gap and initial fidelity. -/
def rate (L Δ F : ℝ) : ℝ := 1 - duration L F * F * Δ

/-- Rewrite the rate in terms of the condition number `L/Δ`, as in Equation (109). -/
theorem rate_condition (L Δ : ℝ) {F : ℝ} (hF : 0 ≤ F) :
    rate L Δ F = 1 - F ^ ((3 : ℝ) / 2) / (4 * (L / Δ)) := by
  have hp : F ^ ((3 : ℝ) / 2) = Real.sqrt F * F := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.rpow_add_one' hF (by norm_num : (1 : ℝ) / 2 + 1 ≠ 0)]
  rw [rate, duration, hp]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- Theorem 13, including monotonicity, the original initial-error factor
and the printed weaker bound. `Δ` may be any positive certified gap. -/
theorem theorem13_fidelity (hψ : IsState ψ) (hlam : ∀ i, lam i ∈ Set.Icc 0 L)
    (hz : lam z = 0) (hd : Δ ∈ Set.Ioc 0 L) (hgap : ∀ i, i ≠ z → Δ ≤ lam i)
    (hinit : 0 < weight ψ z) :
    let F₀ := weight ψ z
    let s := duration L F₀
    let F := fun k => weight (run lam s ψ k) z
    let q := rate L Δ F₀
    q ∈ Set.Ioo 0 1 ∧ Monotone F ∧ ∀ k, 1 - F k ≤ q ^ k * (1 - F₀) ∧ 1 - q ^ k ≤ F k := by
  intro F₀ s F q
  have hL : 0 < L := hd.1.trans_le hd.2
  have hF₀ : F₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hinit, weight_le_one hψ z⟩
  have hs : 0 < s := div_pos (Real.sqrt_pos.mpr hinit) (by positivity)
  have hu : s * L ≤ 1 / 4 := by
    rw [show s * L = Real.sqrt F₀ / 4 by unfold s duration; field_simp]
    exact div_le_div_of_nonneg_right (by simpa using Real.sqrt_le_sqrt hF₀.2) (by norm_num)
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 := by
    have hsd : 0 < s * Δ := mul_pos hs hd.1
    have hu' := (mul_le_mul_of_nonneg_left hd.2 hs.le).trans hu
    change 1 - s * F₀ * Δ ∈ Set.Ioo (0 : ℝ) 1
    constructor
    · linarith only [hu', mul_le_of_le_one_right hsd.le hF₀.2]
    · linarith only [mul_pos hsd hF₀.1]
  have hF (k : ℕ) : F k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨weight_nonneg _ _, weight_le_one (run_state lam s hψ k) _⟩
  have hgain (k : ℕ) : F k * (1 + s * Δ * (1 - F k)) ≤ F (k + 1) := by
    have hv := run_state lam s hψ k
    have he := (lemma3_energyVarianceBounds lam z L Δ (1 - F k) hz
      (fun i => (hlam i).1) (fun i => (hlam i).2) hgap _ hv (by change F k = _; ring)).1
    refine le_trans ?_ (fidelity_gain hv hlam hz hs.le hu)
    apply mul_le_mul_of_nonneg_left _ (hF k).1
    rw [mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left he hs.le) _
  obtain ⟨_, hmono, hbound⟩ :=
    fidelity_sequence F s Δ F₀ hs.le hd.1.le hinit hF rfl hq hgain
  refine ⟨hq, hmono, fun k => ⟨(hbound k).1, ?_⟩⟩
  have hb : 1 - F k ≤ q ^ k * (1 - F₀) := (hbound k).1
  linarith only [hb, mul_nonneg (pow_nonneg hq.1.le k) hF₀.1.le]

/-- The exact QITE-DBI state sequence converges in ground-state fidelity. -/
theorem run_tendsto (hψ : IsState ψ) (hlam : ∀ i, lam i ∈ Set.Icc 0 L)
    (hz : lam z = 0) (hd : Δ ∈ Set.Ioc 0 L) (hgap : ∀ i, i ≠ z → Δ ≤ lam i)
    (hinit : 0 < weight ψ z) :
    Tendsto (fun k => fidelity (basisVec z) (run lam (duration L (weight ψ z)) ψ k))
      atTop (𝓝 1) := by
  simp only [fidelity_basisVec]
  obtain ⟨hq, _, hb⟩ := theorem13_fidelity hψ hlam hz hd hgap hinit
  have hl := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2)
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun k => (hb k).2) (fun k => weight_le_one (run_state lam _ hψ k) z)

end Qatlib.Papers.ImagDBrak24.MainResults.DBIFidelity
