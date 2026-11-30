/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Qatlib.Papers.LowEnergyProd24.RetainedBound.PhysicalCalculus
public import Qatlib.Papers.LowEnergyProd24.WordLeakage.PhysicalConsumer

/-! # One-step and repeated low-energy error with an explicit output cutoff

One final-time leakage cutoff suffices on the whole Duhamel interval. Integrating a
compressed-defect envelope gives the factor `s^(p+1)/(p+1)` on the original word.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Qatlib.Papers.LowEnergyProd24

open Set MeasureTheory
open Qatlib.Foundations.MatrixAlgebra.CommutatorExp
open Qatlib.Foundations.MatrixGeometry.SpectralCutoff
open Qatlib.Papers.LowEnergyProd24.LocalModel
open Qatlib.Papers.LowEnergyProd24.CenterTransport (approximate lowerOrderCancellation stageGenerator totalGenerator)
open Qatlib.Papers.LowEnergyProd24.ProductError (timeBudget timeBudget_nonneg)
open Qatlib.Papers.LowEnergyProd24.RetainedBound.Physical
open Qatlib.Papers.LowEnergyProd24.WordLeakage
open Qatlib.Papers.LowEnergyProd24.WordLeakage.Physical (actual_product_leakage)

variable {N R M k d : ℕ} {J : ℝ}
set_option maxHeartbeats 500000

/-- The final-time majorant dominates every earlier time within the small-step interval. -/
theorem stepExponent_mono_on (L k d : ℕ) (J : ℝ) (hJ : 0 ≤ J)
    (stages : List (ℝ × Fin M)) (p : ℕ) (u s : ℝ) (hu : 0 ≤ u) (hus : u ≤ s)
    (hsmall : 2 * J * k * d * timeBudget stages * s < 1) :
    stepExponent L k d J stages p u ≤ stepExponent L k d J stages p s := by
  let C : ℝ := 2 * J * k * d * timeBudget stages
  let G : ℝ := ((L : ℝ) * (2 * J) * timeBudget stages) * C ^ p
  have hT := timeBudget_nonneg stages
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hden : 0 < 1 - C * s := sub_pos.mpr hsmall
  have hden_le : 1 - C * s ≤ 1 - C * u :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left hus hC) _
  have hratio : G / (1 - C * u) ≤ G / (1 - C * s) :=
    div_le_div_of_nonneg_left hG hden hden_le
  change (G / (1 - C * u)) * u ^ (p + 1) / (p + 1 : ℝ) ≤
    (G / (1 - C * s)) * s ^ (p + 1) / (p + 1 : ℝ)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul hratio (pow_le_pow_left₀ hu hus _) (pow_nonneg hu _)
    (div_nonneg hG hden.le)

/-- The prescribed final-time cutoff bounds the actual intermediate leakage by `θ`. -/
theorem leakage_uniform (h : PhysicalHamiltonian N R M k d J)
    (hJ : 0 < J) (hk : 0 < k) (hd : 0 < d) (L : ℕ)
    (hL : ∀ m, (h.labels m).card ≤ L) (stages : List (ℝ × Fin M))
    (p : ℕ) (hp : 0 < p) (horder : lowerOrderCancellation h stages p)
    (s Δ θ : ℝ) (hθ : 0 < θ) (hsmall : 2 * J * k * d * timeBudget stages * s < 1)
    (u : ℝ) (hu : u ∈ Icc 0 s) :
    ‖high h.total h.total_hermitian (toleranceCutoff L k d J stages p s Δ θ) *
      approximate h stages u * low h.total h.total_hermitian Δ‖ ≤ θ := by
  have hT := timeBudget_nonneg stages
  have hsmall' : 2 * J * k * d * timeBudget stages * u < 1 :=
    (mul_le_mul_of_nonneg_left hu.2 (by positivity)).trans_lt hsmall
  have hb := actual_product_leakage h hJ hk hd L hL stages p hp horder u hu.1 hsmall' Δ
    (toleranceCutoff L k d J stages p s Δ θ)
  have hm := stepExponent_mono_on L k d J hJ.le stages p u s hu.1 hu.2 hsmall
  have harg : -(1 / (2 * J * k * d)) * (toleranceCutoff L k d J stages p s Δ θ - Δ) +
      stepExponent L k d J stages p s = Real.log θ := by
    unfold toleranceCutoff
    field_simp
    ring
  exact hb.trans ((Real.exp_le_exp.mpr (add_le_add le_rfl hm)).trans_eq
    (by rw [harg, Real.exp_log hθ]))

private theorem continuous_defect (h : PhysicalHamiltonian N R M k d J)
    (stages : List (ℝ × Fin M)) : Continuous (hamiltonianDefect h stages) := by
  unfold hamiltonianDefect
  exact ((generator_continuous (stages.map (stageGenerator h))).sub
    (continuous_const (y := totalGenerator h))).const_smul Complex.I

/-- Combine the retained Duhamel integral and leakage into one low-sector step bound. -/
theorem one_step_cutoff_error (h : PhysicalHamiltonian N R M k d J)
    (hJ : 0 < J) (hk : 0 < k) (hd : 0 < d) (L : ℕ)
    (hL : ∀ m, (h.labels m).card ≤ L) (stages : List (ℝ × Fin M))
    (p : ℕ) (hp : 0 < p) (horder : lowerOrderCancellation h stages p)
    (s Δ θ A : ℝ) (hs : 0 ≤ s) (hθ : 0 < θ) (hθone : θ ≤ 1)
    (hsmall : 2 * J * k * d * timeBudget stages * s < 1)
    (hretained : let Λ := toleranceCutoff L k d J stages p s Δ θ;
      ∀ u ∈ Icc 0 s, ‖low h.total h.total_hermitian Λ * hamiltonianDefect h stages u *
        low h.total h.total_hermitian Λ‖ ≤ A * u ^ p) :
    ‖(approximate h stages s - evolve h.total s) * low h.total h.total_hermitian Δ‖ ≤
      A * s ^ (p + 1) / (p + 1) + θ * (1 + ∫ u in (0 : ℝ)..s, ‖hamiltonianDefect h stages u‖) := by
  let Λ := toleranceCutoff L k d J stages p s Δ θ
  let E := hamiltonianDefect h stages
  let P := low h.total h.total_hermitian Λ
  let Q := high h.total h.total_hermitian Λ
  let S := low h.total h.total_hermitian Δ
  have hE : Continuous E := continuous_defect h stages
  have hW : Continuous (approximate h stages) := word_continuous _
  have hc : Continuous (fun u : ℝ => ‖P * E u * P‖) :=
    ((continuous_const.mul hE).mul continuous_const).norm
  have hl : Continuous (fun u : ℝ => ‖Q * approximate h stages u * S‖) :=
    ((continuous_const.mul hW).mul continuous_const).norm
  have hlu (u : ℝ) (hu : u ∈ Icc 0 s) : ‖Q * approximate h stages u * S‖ ≤ θ :=
    leakage_uniform h hJ hk hd L hL stages p hp horder s Δ θ hθ hsmall u hu
  have hci : (∫ u in (0 : ℝ)..s, ‖P * E u * P‖) ≤ A * s ^ (p + 1) / (p + 1) := by
    calc
      _ ≤ ∫ u in (0 : ℝ)..s, A * u ^ p :=
        intervalIntegral.integral_mono_on hs (hc.intervalIntegrable 0 s)
          ((continuous_const.mul (continuous_id.pow p)).intervalIntegrable 0 s) hretained
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_pow]; simp [mul_div_assoc]
  have hli : (∫ u in (0 : ℝ)..s, ‖E u‖ * ‖Q * approximate h stages u * S‖) ≤
      (∫ u in (0 : ℝ)..s, ‖E u‖) * θ := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on hs ((hE.norm.mul hl).intervalIntegrable 0 s)
      ((hE.norm.mul continuous_const).intervalIntegrable 0 s)
      (fun u hu => mul_le_mul_of_nonneg_left (hlu u hu) (norm_nonneg _))
  have hΛ : Δ ≤ Λ := toleranceCutoff_ge L k d J hJ.le stages p s Δ θ hs hsmall hθ hθone
  have hret := retained_integral h stages s Δ Λ hs
  have hsplit := error_sector_split h stages s Δ Λ hΛ
  have hlend := hlu s ⟨hs, le_rfl⟩
  calc
    _ ≤ ‖P * (approximate h stages s - evolve h.total s) * S‖ +
        ‖Q * approximate h stages s * S‖ := hsplit
    _ ≤ (A * s ^ (p + 1) / (p + 1) + (∫ u in (0 : ℝ)..s, ‖E u‖) * θ) + θ :=
      add_le_add (hret.trans (add_le_add hci hli)) hlend
    _ = _ := by dsimp [E]; ring

/-- Upper budget for the contribution of actual leakage, including the Duhamel remainder. -/
noncomputable def leakageAllocation (ζ G : ℝ) : ℝ := min 1 (ζ / (1 + G))

private theorem leakageAllocation_budget (ζ G : ℝ) (hζ : 0 < ζ) (hG : 0 ≤ G) :
    0 < leakageAllocation ζ G ∧ leakageAllocation ζ G ≤ 1 ∧
      leakageAllocation ζ G * (1 + G) ≤ ζ := by
  have hD : 0 < 1 + G := by positivity
  refine ⟨lt_min zero_lt_one (div_pos hζ hD), min_le_left _ _, ?_⟩
  exact (mul_le_mul_of_nonneg_right (min_le_right 1 (ζ / (1 + G))) hD.le).trans_eq
    (div_mul_cancel₀ _ hD.ne')

/-- Select the cutoff to pay an additive leakage budget, then execute the original word `r` times. -/
theorem repeated_cutoff_budget (h : PhysicalHamiltonian N R M k d J)
    (hJ : 0 < J) (hk : 0 < k) (hd : 0 < d) (L : ℕ)
    (hL : ∀ m, (h.labels m).card ≤ L) (stages : List (ℝ × Fin M))
    (p : ℕ) (hp : 0 < p) (horder : lowerOrderCancellation h stages p)
    (s Δ ζ A : ℝ) (hs : 0 ≤ s) (hζ : 0 < ζ)
    (hsmall : 2 * J * k * d * timeBudget stages * s < 1)
    (hretained : let G := ∫ u in (0 : ℝ)..s, ‖hamiltonianDefect h stages u‖
      let Λ := toleranceCutoff L k d J stages p s Δ (leakageAllocation ζ G)
      ∀ u ∈ Icc 0 s, ‖low h.total h.total_hermitian Λ * hamiltonianDefect h stages u *
        low h.total h.total_hermitian Λ‖ ≤ A * u ^ p) (r : ℕ) :
    ‖(approximate h stages s ^ r - evolve h.total s ^ r) * low h.total h.total_hermitian Δ‖ ≤
      (r : ℝ) * (A * s ^ (p + 1) / (p + 1) + ζ) := by
  let G := ∫ u in (0 : ℝ)..s, ‖hamiltonianDefect h stages u‖
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg_of_forall hs (fun _ => norm_nonneg _)
  obtain ⟨hθ, hθone, hbudget⟩ := leakageAllocation_budget ζ G hζ hG
  have hstep := one_step_cutoff_error h hJ hk hd L hL stages p hp horder s Δ
    (leakageAllocation ζ G) A hs hθ hθone hsmall hretained
  exact (repeated_error h stages s Δ r).trans
    (mul_le_mul_of_nonneg_left (hstep.trans (add_le_add le_rfl hbudget)) (by positivity))

/-- A sufficient number of segments for a fixed retained coefficient and half the error budget. -/
noncomputable def retainedSteps (p : ℕ) (A T ε : ℝ) : ℕ :=
  max 1 (Nat.ceil ((2 * A * T ^ (p + 1) / ((p + 1) * ε)) ^ (1 / (p : ℝ))))

/-- The explicit step count leaves the other half of the tolerance for allocated leakage. -/
theorem retainedSteps_budget (p : ℕ) (hp : 0 < p) (A T ε : ℝ)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hε : 0 < ε) :
    let r := retainedSteps p A T ε
    let s := T / (r : ℝ)
    (r : ℝ) * (A * s ^ (p + 1) / (p + 1) + ε / (2 * r)) ≤ ε := by
  let r := retainedSteps p A T ε
  let x := 2 * A * T ^ (p + 1) / ((p + 1) * ε)
  have hr : (0 : ℝ) < r := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hroot : x ^ (1 / (p : ℝ)) ≤ (r : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right 1 (Nat.ceil (x ^ (1 / (p : ℝ))))))
  have hpow : x ≤ (r : ℝ) ^ p := by
    have ht := pow_le_pow_left₀ (Real.rpow_nonneg hx (1 / (p : ℝ))) hroot p
    rwa [← Real.rpow_mul_natCast hx, one_div_mul_cancel hp'.ne', Real.rpow_one] at ht
  have hden : 0 < ((p : ℝ) + 1) * ε := by positivity
  have hmul := (div_le_iff₀ hden).mp (show 2 * A * T ^ (p + 1) / _ ≤ (r : ℝ) ^ p from hpow)
  have hterm : A * T ^ (p + 1) / (((p : ℝ) + 1) * (r : ℝ) ^ p) ≤ ε / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hmul]
  change (r : ℝ) * (A * (T / (r : ℝ)) ^ (p + 1) / (p + 1) + ε / (2 * r)) ≤ ε
  calc
    _ = A * T ^ (p + 1) / (((p : ℝ) + 1) * (r : ℝ) ^ p) + ε / 2 := by
      rw [div_pow, pow_succ (r : ℝ)]
      field_simp
    _ ≤ _ := by linarith only [hterm]

/-- The actual repeated list of physical stage exponentials. -/
noncomputable def stepWord (h : PhysicalHamiltonian N R M k d J)
    (stages : List (ℝ × Fin M)) (s : ℝ) (r : ℕ) : List (Matrix (Register N) (Register N) ℂ) :=
  (List.replicate r (stages.map fun a => NormedSpace.exp (s • stageGenerator h a))).flatten

/-- The word evaluates to the repeated formula and uses exactly `r * stages.length` exponentials. -/
theorem stepWord_semantics (h : PhysicalHamiltonian N R M k d J)
    (stages : List (ℝ × Fin M)) (s : ℝ) (r : ℕ) :
    (stepWord h stages s r).prod = approximate h stages s ^ r ∧
      (stepWord h stages s r).length = r * stages.length := by
  have hword (xs : List (Matrix (Register N) (Register N) ℂ)) :
      word xs s = (xs.map fun X => NormedSpace.exp (s • X)).prod := by
    induction xs with
    | nil => rfl
    | cons X xs ih => simp only [word, List.map_cons, List.prod_cons, ih]
  constructor
  · simp [stepWord, approximate, hword, List.prod_flatten, List.map_map, Function.comp_def]
  · simp [stepWord, List.length_flatten]

/-- Run the computed number of physical steps with the selected leakage cutoff. -/
theorem scheduled_cutoff_error (h : PhysicalHamiltonian N R M k d J)
    (hJ : 0 < J) (hk : 0 < k) (hd : 0 < d) (L : ℕ)
    (hL : ∀ m, (h.labels m).card ≤ L) (stages : List (ℝ × Fin M))
    (p : ℕ) (hp : 0 < p) (horder : lowerOrderCancellation h stages p)
    (T Δ A ε : ℝ) (hT : 0 ≤ T) (hA : 0 ≤ A) (hε : 0 < ε)
    (hsmall : 2 * J * k * d * timeBudget stages * (T / (retainedSteps p A T ε : ℝ)) < 1)
    (hretained : let r := retainedSteps p A T ε
      let s := T / (r : ℝ)
      let G := ∫ u in (0 : ℝ)..s, ‖hamiltonianDefect h stages u‖
      let Λ := toleranceCutoff L k d J stages p s Δ (leakageAllocation (ε / (2 * r)) G)
      ∀ u ∈ Icc 0 s, ‖low h.total h.total_hermitian Λ * hamiltonianDefect h stages u *
        low h.total h.total_hermitian Λ‖ ≤ A * u ^ p) :
    let r := retainedSteps p A T ε
    let s := T / (r : ℝ)
    let code := stepWord h stages s r
    code.length = r * stages.length ∧
      ‖(code.prod - evolve h.total T) * low h.total h.total_hermitian Δ‖ ≤ ε := by
  let r := retainedSteps p A T ε
  let s := T / (r : ℝ)
  have hr : (0 : ℝ) < r := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  have hs : 0 ≤ s := div_nonneg hT hr.le
  have hz : 0 < ε / (2 * (r : ℝ)) := by positivity
  have htime : (r : ℝ) * s = T := by dsimp [s]; field_simp
  have hevo : evolve h.total s ^ r = evolve h.total T := by
    rw [evolve, evolve, ← Matrix.exp_nsmul]
    congr 1
    rw [← htime]
    ext i j
    simp [Matrix.smul_apply, Complex.ofReal_mul, nsmul_eq_mul]
    ring
  obtain ⟨hword, hcount⟩ := stepWord_semantics h stages s r
  refine ⟨hcount, ?_⟩
  change ‖((stepWord h stages s r).prod - evolve h.total T) * low h.total h.total_hermitian Δ‖ ≤ ε
  rw [hword, ← hevo]
  exact (repeated_cutoff_budget h hJ hk hd L hL stages p hp horder s Δ (ε / (2 * r)) A hs hz
    hsmall hretained r).trans (retainedSteps_budget p hp A T ε hA hT hε)

end Qatlib.Papers.LowEnergyProd24
