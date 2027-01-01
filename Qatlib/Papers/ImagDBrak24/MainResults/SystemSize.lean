/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.GeometricFidelity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# System-size scaling of a DB-QITE step

The discussion on page 3 of [GluzaEtAl2024ImagDBrak] concerns the
improvement from one step. Under a constant positive gap lower bound
and a linear spectral radius upper bound, the chosen step, the energy
gain per unit variance and the fidelity gain per unit `F(1-F)` all have
inverse-cubic lower bounds. A separate cost estimate for the same
unfolding keeps the prices of the primitive operations explicit.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults

open Filter Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.RiemannQITE25.MainResults.Word
open scoped Asymptotics Matrix.Norms.L2Operator

/-- At the gap step, a radius bound `B` controls the actual improvements
at any circuit level. Positive variance gives strict cooling beyond `s V`.
The inequalities use products to include zero variance and exact overlap. -/
theorem dbqiteRun_scaled_gain {ι : Type} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} {z : ι} {Δ B : ℝ} (hg : DBQITEGround lam z Δ)
    (hB : ‖diagHam lam‖ ≤ B) (x₀ : ι) (U₀ : unitaryGroup ι ℂ) (k : ℕ) :
    let s := dbqiteGapStep lam Δ
    let ψ := dbqiteRun lam x₀ (fun _ => s) U₀
    let V := energyVariance lam (ψ k)
    let F := weight (ψ k) z
    let drop := expectedEnergy lam (ψ k) - expectedEnergy lam (ψ (k+1))
    Δ ≤ 12 * B^3 * s ∧ Δ * V ≤ 8 * B^3 * drop ∧
      Δ^2 * (F * (1-F)) ≤ 12 * B^3 * (weight (ψ (k+1)) z - F) ∧
      (0 < V → s * V < drop) := by
  intro s ψ V F drop
  have hr : 0 < ‖diagHam lam‖ := zero_lt_one.trans_le hg.radius
  have hb := hr.trans_le hB
  have hψ : IsState (ψ k) := dbqiteRun_isState lam x₀ _ U₀ k
  have hv : 0 ≤ V := energyVariance_nonneg lam hψ
  have hf : 0 ≤ F * (1-F) :=
    mul_nonneg (weight_nonneg _ _) (sub_nonneg.mpr (weight_le_one hψ z))
  have hstep : Δ ≤ 12 * B^3 * s := by
    have he : 12 * ‖diagHam lam‖^3 * s = Δ :=
      mul_div_cancel₀ _ (by positivity)
    exact he.ge.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le hB 3) (by norm_num)) hg.step_pos.le)
  have he : 3/2 * s * V ≤ drop := by
    have hrm := (dbqite_energy_remainder hψ hg.step_pos.le hg.radius (l := 0)
      (by simpa using hg.band)).2
    have hp := mul_le_mul_of_nonneg_right hg.step_bound (mul_nonneg hg.step_pos.le hv)
    have hn : ψ (k+1) = dbqiteNext lam s (ψ k) := dbqiteRun_succ lam x₀ _ U₀ k
    unfold drop
    rw [hn]
    unfold V s at *
    linarith only [hrm, hp, mul_nonneg hg.step_pos.le hv]
  have hfg : s * Δ * (F * (1-F)) ≤ weight (ψ (k+1)) z - F := by
    have h : F * (1 + s * Δ * (1 - F)) ≤ weight (ψ (k+1)) z :=
      dbqiteRun_gap_gain hg x₀ U₀ k
    linarith only [h]
  refine ⟨hstep, ?_, ?_, fun h => ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hstep hv,
      mul_le_mul_of_nonneg_left he (pow_nonneg hb.le 3)]
  · linarith only [mul_le_mul_of_nonneg_right hstep (mul_nonneg hg.pos.le hf),
      mul_le_mul_of_nonneg_left hfg (pow_nonneg hb.le 3)]
  · have hp : 0 < s*V := mul_pos hg.step_pos h
    linarith only [he, hp]

private theorem inverse_cubic_order {f g : ℕ → ℝ} {r C : ℝ} (hr : 0 < r)
    (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ r * f n ≤ C * (n:ℝ)^3 * g n) (hC : 0 ≤ C) :
    (fun n => f n / (n:ℝ)^3) =O[atTop] g := by
  apply Asymptotics.IsBigO.of_bound (C / r)
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn₀
  rw [Real.norm_of_nonneg (div_nonneg hn.1 (by positivity)), Real.norm_eq_abs,
    div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hr]
  linarith only [hn.2, mul_le_mul_of_nonneg_left (le_abs_self (g n))
    (show 0 ≤ C * (n:ℝ)^3 by positivity)]

/-- System-size scaling over a family of actual qubit registers. With a
uniform gap lower bound and a linear norm upper bound one obtains a
polynomial step and polynomial gains for constant positive variance or
constant fidelity in `(0,1)`. The estimates retain both factors for
families where the initial states depend on the register size. -/
theorem dbqiteRun_size_orders
    (lam : ∀ n : ℕ, Reg n → ℝ) (x₀ z : ∀ n : ℕ, Reg n)
    (U₀ : ∀ n : ℕ, unitaryGroup (Reg n) ℂ) (gap : ℕ → ℝ)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hspec : ∀ᶠ n in atTop, DBQITEGround (lam n) (z n) (gap n) ∧
      δ ≤ gap n ∧ ‖diagHam (lam n)‖ ≤ C*n) :
    let s := fun n => dbqiteGapStep (lam n) (gap n)
    let ψ := fun n => dbqiteRun (lam n) (x₀ n) (fun _ => s n) (U₀ n)
    let E := fun n k => expectedEnergy (lam n) (ψ n k)
    let V := fun n => energyVariance (lam n) (ψ n 0)
    let F := fun n k => weight (ψ n k) (z n)
    ((fun n : ℕ => 1 / (n:ℝ)^3) =O[atTop] s) ∧
      ((fun n => V n / (n:ℝ)^3) =O[atTop] fun n => E n 0 - E n 1) ∧
      ((fun n => F n 0 * (1 - F n 0) / (n:ℝ)^3) =O[atTop] fun n => F n 1 - F n 0) := by
  intro s ψ E V F
  refine ⟨inverse_cubic_order (f := fun _ => 1) (C := 12*C^3) hδ ?_ (by positivity),
    inverse_cubic_order (f := V) (C := 8*C^3) hδ ?_ (by positivity),
    inverse_cubic_order (f := fun n => F n 0 * (1 - F n 0)) (C := 12*C^3)
      (pow_pos hδ 2) ?_ (by positivity)⟩
  · filter_upwards [hspec] with n hn
    have hb := (dbqiteRun_scaled_gain hn.1 hn.2.2 (x₀ n) (U₀ n) 0).1
    rw [mul_pow, ← mul_assoc] at hb
    exact ⟨zero_le_one, (mul_one δ).le.trans (hn.2.1.trans hb)⟩
  · filter_upwards [hspec] with n hn
    have hv : 0 ≤ V n := energyVariance_nonneg (lam n)
      (dbqiteRun_isState (lam n) (x₀ n) (fun _ => s n) (U₀ n) 0)
    have hb := (dbqiteRun_scaled_gain hn.1 hn.2.2 (x₀ n) (U₀ n) 0).2.1
    rw [mul_pow, ← mul_assoc] at hb
    exact ⟨hv, (mul_le_mul_of_nonneg_right hn.2.1 hv).trans hb⟩
  · filter_upwards [hspec] with n hn
    have hp := dbqiteRun_isState (lam n) (x₀ n) (fun _ => s n) (U₀ n) 0
    have hf : 0 ≤ F n 0 * (1 - F n 0) :=
      mul_nonneg (weight_nonneg _ _) (sub_nonneg.mpr (weight_le_one hp _))
    have hb := (dbqiteRun_scaled_gain hn.1 hn.2.2 (x₀ n) (U₀ n) 0).2.2.1
    rw [mul_pow, ← mul_assoc (12:ℝ) (C^3)] at hb
    exact ⟨hf, (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hn.2.1 2) hf).trans hb⟩

/-- One step has the same polynomial depth upper bound as its three primitive
prices in the sequential charge model, including the input preparation.
This holds for every step-size family. -/
theorem dbqite_single_charge_order (s : ℕ → ℝ) {a b c : ℕ → ℕ} {d : ℕ}
    (ha : (fun n => (a n : ℝ)) =O[atTop] fun n => (n:ℝ)^d)
    (hb : (fun n => (b n : ℝ)) =O[atTop] fun n => (n:ℝ)^d)
    (hc : (fun n => (c n : ℝ)) =O[atTop] fun n => (n:ℝ)^d) :
    (fun n => (charge (a n) (b n) (c n) (prepareWord gcStep (fun _ => s n) 1) : ℝ))
      =O[atTop] fun n => (n:ℝ)^d := by
  apply (((ha.const_mul_left 3).add (hb.const_mul_left 2)).add hc).congr_left
  intro n
  have h := gc_word_charge (fun _ => s n) 1 (a n) (b n) (c n)
  exact_mod_cast (show 3 * a n + 2 * b n + c n =
    charge (a n) (b n) (c n) (prepareWord gcStep (fun _ => s n) 1) by omega)

end Qatlib.Papers.ImagDBrak24.MainResults
