/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.SpectralITE
import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# A sufficient imaginary-time duration

Equations (45), (56)–(58) of arXiv:2412.04554v2. In the pure-state
problem one can keep the original probabilities of excited energies.
Consequently only the first occupied excited bin of the density condition
is needed to justify the printed duration. The parameter `B` is `c_H L`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.ITEDuration

open Qatlib.Papers.RiemannQITE25.MainResults.PureFlow
open Qatlib.Papers.ImagDBrak24.MainResults.SpectralITE

variable {d : ℕ} {lam : Fin d → ℝ} {ψ : Fin d → ℂ} {z : Fin d} {t Δ B F δ : ℝ}

/-- Count eigenvalues with multiplicity in the source's half-open bins,
using energies relative to the selected ground coordinate. -/
def bin (lam : Fin d → ℝ) (z : Fin d) (Δ : ℝ) (m : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i => lam i - lam z ∈ Set.Ico (m * Δ) ((m + 1 : ℝ) * Δ)

/-- Hastings' density bound in Equation (45), written with `B = c_H L`. -/
def densityBound (lam : Fin d → ℝ) (z : Fin d) (Δ B : ℝ) : Prop :=
  ∀ m : ℕ, ((bin lam z Δ m).card : ℝ) ≤ B ^ m / m.factorial

/-- The first excited bin contains the gap eigenvalue. -/
theorem first_bin (hΔ : 0 < Δ) (he : ∃ i, lam i - lam z = Δ)
    (hb : densityBound lam z Δ B) : 1 ≤ B := by
  obtain ⟨i,hi⟩ := he
  have hm : i ∈ bin lam z Δ 1 := by
    simp only [bin, Finset.mem_filter, Finset.mem_univ, true_and, hi, Set.mem_Ico, Nat.cast_one]
    constructor <;> linarith
  have h : (1 : ℝ) ≤ (bin lam z Δ 1).card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨i, hm⟩ : 1 ≤ (bin lam z Δ 1).card)
  exact h.trans (by simpa using hb 1)

/-- The error parameter in Equation (56). -/
def tolerance (B Δ F t : ℝ) : ℝ := (Real.exp (Real.exp (-2 * t * Δ) * B) - 1) / F

/-- Equation (56) follows already from the spectral gap and `B ≥ 1`. -/
theorem source_bound (hψ : IsState ψ) (ht : 0 ≤ t)
    (hgap : ∀ i, i ≠ z → Δ ≤ lam i - lam z) (hi : 0 < weight ψ z) (hB : 1 ≤ B) :
    let e := tolerance B Δ (weight ψ z) t
    1 - e ≤ 1 / (1 + e) ∧
    1 / (1 + e) ≤ fidelity (basisVec z) (trajectory (diagHam lam) (WithLp.toLp 2 ψ) t).ofLp := by
  intro e
  let x := Real.exp (-2 * t * Δ)
  let F := weight ψ z
  have hx : 0 < x := Real.exp_pos _
  have hF : 0 < F := hi
  have hu : x * (1 - F) ≤ Real.exp (x * B) - 1 := by
    have h := mul_le_mul_of_nonneg_left (show 1 - F ≤ B by linarith) hx.le
    linarith only [h, Real.add_one_le_exp (x * B)]
  have hm : 0 ≤ 1 - F := sub_nonneg.mpr (weight_le_one hψ z)
  have he : 0 ≤ e := div_nonneg ((mul_nonneg hx.le hm).trans hu) hF.le
  refine ⟨?_, le_trans ?_ (gap_fidelity hψ ht hgap hi)⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg e]
  · change 1 / (1 + e) ≤ F / (F + x * (1 - F))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : F * e = Real.exp (x * B) - 1 := mul_div_cancel₀ _ hF.ne'
    linarith

/-- Sufficient time in Equation (57) for initial fidelity `F`. -/
def duration (B Δ F δ : ℝ) : ℝ :=
  Real.log (B / Real.log (1 + δ * F)) / (2 * Δ)

/-- The printed time is nonnegative, realizes the requested error
parameter exactly and has the logarithmic upper bound of Equation (58). -/
theorem duration_bounds (hB : 1 ≤ B) (hd : 0 < Δ) (hf : F ∈ Set.Ioc (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ duration B Δ F δ ∧ tolerance B Δ F (duration B Δ F δ) = δ ∧
      duration B Δ F δ ≤ Real.log (2 * B / (δ * F)) / (2 * Δ) := by
  let x := δ * F
  let y := Real.log (1 + x)
  have hb : 0 < B := by linarith
  have hx : 0 < x := mul_pos hδ.1 hf.1
  have hu : x ≤ 1 := (mul_le_of_le_one_right hδ.1.le hf.2).trans hδ.2
  have hy : 0 < y := Real.log_pos (by linarith)
  have hxy : y ≤ x := by unfold y; linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by positivity)]
  have hlo : x ≤ 2 * y := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (1 + x)⁻¹ by positivity)
    rw [Real.log_inv, inv_eq_one_div, le_sub_iff_add_le, le_div_iff₀ (by positivity)] at h
    change (-y + 1) * (1 + x) ≤ 1 at h
    nlinarith
  have ht : 1 ≤ B / y := (one_le_div hy).mpr (hxy.trans (hu.trans hB))
  refine ⟨div_nonneg (Real.log_nonneg ht) (by positivity), ?_, ?_⟩
  · have ha : -2 * duration B Δ F δ * Δ = -Real.log (B / y) := by
      change -2 * (Real.log (B / y) / (2 * Δ)) * Δ = _
      field_simp
    rw [tolerance, ha, Real.exp_neg, Real.exp_log (by positivity), inv_div,
      div_mul_cancel₀ _ hb.ne', show Real.exp y = 1 + x from Real.exp_log (by positivity)]
    rw [add_sub_cancel_left, show x = δ * F from rfl, mul_div_cancel_right₀ _ hf.1.ne']
  · apply div_le_div_of_nonneg_right _ (by positivity)
    refine Real.log_le_log (show 0 < B / y by positivity) ?_
    rw [div_le_div_iff₀ hy hx]
    linarith only [mul_le_mul_of_nonneg_left hlo hb.le]

/-- The source density assumption, exact gap and initial data jointly
certify the target fidelity for the normalized matrix exponential. -/
theorem duration_suffices (hψ : IsState ψ) (hd : 0 < Δ)
    (hgap : ∀ i, i ≠ z → Δ ≤ lam i - lam z) (he : ∃ i, lam i - lam z = Δ)
    (hb : densityBound lam z Δ B) (hi : 0 < weight ψ z) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    let t := duration B Δ (weight ψ z) δ
    1 - δ ≤ fidelity (basisVec z) (trajectory (diagHam lam) (WithLp.toLp 2 ψ) t).ofLp := by
  have hB := first_bin hd he hb
  obtain ⟨ht, ha, _⟩ := duration_bounds hB hd ⟨hi, weight_le_one hψ z⟩ hδ
  have h := source_bound hψ ht hgap hi hB
  dsimp only at h
  rw [ha] at h
  exact h.1.trans h.2

end Qatlib.Papers.ImagDBrak24.MainResults.ITEDuration
