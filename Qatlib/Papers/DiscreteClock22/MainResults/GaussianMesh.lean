/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockSecondDifference
public import Qatlib.Papers.DiscreteClock22.MainResults.GaussianMove
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A Gaussian mesh bound with the cyclic seam

The position-space estimate for [DiscreteClock22], Lemma 6 separates
ordinary samples of a smooth Gaussian from the at most two second
differences that cross the cut of the centered cyclic coordinate.
-/

set_option autoImplicit false

open Qatlib.Concepts.QuditTeleport.TeleportCore
open scoped BigOperators

namespace Qatlib.Papers.DiscreteClock22.MainResults

/-- The sampled real Gaussian in grid coordinates and mesh-to-width ratio `a`. -/
noncomputable def sampleGauss (a x : ℝ) : ℝ := Real.exp (-((a * x) ^ 2))

private noncomputable def sampleSlope (a x : ℝ) : ℝ := (-2 * a ^ 2 * x) * sampleGauss a x

private theorem sample_hasDeriv (a x : ℝ) :
    HasDerivAt (sampleGauss a) (sampleSlope a x) x := by
  have h := (((hasDerivAt_id x).const_mul a).pow 2).neg.exp
  convert h using 1
  · rfl
  · change sampleSlope a x = sampleGauss a x * -(2 * (a * x) ^ (2 - 1 : ℕ) * (a * 1))
    norm_num [sampleSlope]
    ring

private theorem slope_hasDeriv (a x : ℝ) :
    HasDerivAt (sampleSlope a) ((4 * a ^ 2 * (a * x) ^ 2 - 2 * a ^ 2) * sampleGauss a x) x := by
  have h := ((hasDerivAt_id x).const_mul (-2 * a ^ 2)).mul (sample_hasDeriv a x)
  convert h using 1
  · rfl
  · simp only [sampleSlope, id_eq, mul_one]
    ring

private theorem slope_deriv_le (a x : ℝ) : ‖deriv (sampleSlope a) x‖ ≤ 6 * a ^ 2 := by
  rw [(slope_hasDeriv a x).deriv]
  let t := (a * x) ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have he : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_one (Real.exp_pos t)).mpr
    linarith [Real.add_one_le_exp t]
  change ‖(4 * a ^ 2 * t - 2 * a ^ 2) * Real.exp (-t)‖ ≤ _
  rw [sub_mul]
  calc
    _ ≤ ‖4 * a ^ 2 * t * Real.exp (-t)‖ + ‖2 * a ^ 2 * Real.exp (-t)‖ := norm_sub_le _ _
    _ = 4 * a ^ 2 * (t * Real.exp (-t)) + 2 * a ^ 2 * Real.exp (-t) := by
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_assoc (4 * a ^ 2)]
    _ ≤ 4 * a ^ 2 * 1 + 2 * a ^ 2 * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
        (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = _ := by ring

/-- A second difference of the smooth sampled Gaussian has the square
of the mesh-to-width ratio as its prefactor. -/
theorem gaussian_second_real (a x : ℝ) :
    |(sampleGauss a (x + 2) - sampleGauss a (x + 1)) -
      (sampleGauss a (x + 1) - sampleGauss a x)| ≤ 6 * a ^ 2 := by
  have hsl (y : ℝ) : ‖sampleSlope a (y + 1) - sampleSlope a y‖ ≤ 6 * a ^ 2 := by
    have hm := (convex_Icc y (y + 1)).norm_image_sub_le_of_norm_deriv_le
      (f := sampleSlope a) (C := 6 * a ^ 2)
      (fun s _ => (slope_hasDeriv a s).differentiableAt) (fun s _ => slope_deriv_le a s)
      (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
    simpa only [add_sub_cancel_left, norm_one, mul_one] using hm
  let D : ℝ → ℝ := fun y => sampleGauss a (y + 1) - sampleGauss a y
  have hD (y : ℝ) : HasDerivAt D (sampleSlope a (y + 1) - sampleSlope a y) y := by
    have h : HasDerivAt (fun s => sampleGauss a (s + 1)) (sampleSlope a (y + 1)) y := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        ((sample_hasDeriv a (y + 1)).comp y ((hasDerivAt_id y).add_const 1))
    exact h.sub (sample_hasDeriv a y)
  have hm := (convex_Icc x (x + 1)).norm_image_sub_le_of_norm_deriv_le
    (f := D) (C := 6 * a ^ 2)
    (fun y _ => (hD y).differentiableAt)
    (fun y _ => by rw [(hD y).deriv]; exact hsl y)
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  simpa only [D, Real.norm_eq_abs, add_sub_cancel_left, abs_one, mul_one,
    show x + 1 + 1 = x + 2 by ring] using hm

variable {N : ℕ} [NeZero N]

private theorem signed_unique {z : ZMod N} {x : ℤ}
    (hl : -(N : ℤ) < 2 * x) (hu : 2 * x ≤ N) (hx : (x : ZMod N) = z) :
    z.valMinAbs = x := by
  have hb := z.valMinAbs_mem_Ioc
  change -(N : ℤ) < z.valMinAbs * 2 ∧ z.valMinAbs * 2 ≤ (N : ℤ) at hb
  have he : (z.valMinAbs : ZMod N) = (x : ZMod N) := (ZMod.coe_valMinAbs z).trans hx.symm
  have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp he
  by_cases h : z.valMinAbs ≤ x
  · have : x - z.valMinAbs = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hh
    omega
  · have hd : (N : ℤ) ∣ z.valMinAbs - x := by simpa only [neg_sub] using dvd_neg.mpr hh
    have : z.valMinAbs - x = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hd
    omega

private theorem gauss_signed (δ σ : ℝ) (c j : ZMod N) :
    gaussAmp δ σ c j = sampleGauss (δ / σ) ((j - c).valMinAbs : ℝ) := by
  unfold gaussAmp sampleGauss
  rw [← clock_abs_index, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  congr 2
  rw [← div_mul_eq_mul_div]
  have hsq : (δ / σ * |((j - c).valMinAbs : ℝ)|) ^ 2 =
      (δ / σ * ((j - c).valMinAbs : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
  exact hsq

/-- A second difference that stays inside the centered coordinate
interval has the smooth-sample bound for the normalized Gaussian. -/
theorem gauss_second_interior (δ σ : ℝ) (c j : ZMod N)
    (h : -(N : ℤ) < 2 * ((j - c).valMinAbs - 2)) :
    ‖clockSecond (gaussState δ σ c) j‖ ≤
      Real.sqrt ((gaussMass δ σ c)⁻¹) * (6 * (δ / σ) ^ 2) := by
  let z := (j - c).valMinAbs
  have hb := (j - c).valMinAbs_mem_Ioc
  change -(N : ℤ) < z * 2 ∧ z * 2 ≤ (N : ℤ) at hb
  have h1 : (j - 1 - c).valMinAbs = z - 1 := by
    apply signed_unique (by dsimp [z] at *; omega) (by omega)
    dsimp only [z]
    rw [Int.cast_sub, Int.cast_one, ZMod.coe_valMinAbs]
    abel
  have h2 : (j - 1 - 1 - c).valMinAbs = z - 2 := by
    apply signed_unique h (by omega)
    rw [Int.cast_sub, Int.cast_ofNat, ZMod.coe_valMinAbs]
    ring
  let x : ℝ := (z : ℝ) - 2
  let a := δ / σ
  let b := Real.sqrt ((gaussMass δ σ c)⁻¹)
  have hs (j : ZMod N) : gaussState δ σ c j =
      ((b * sampleGauss a ((j - c).valMinAbs : ℝ) : ℝ) : ℂ) := by
    rw [gaussState, gauss_signed]
  rw [clockSecond, hs, hs, hs, h1, h2]
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub,
    abs_mul, Int.cast_sub, Int.cast_one, Int.cast_ofNat]
  have hb₀ : 0 ≤ b := Real.sqrt_nonneg _
  rw [abs_of_nonneg hb₀]
  apply mul_le_mul_of_nonneg_left _ hb₀
  change |(sampleGauss a x - sampleGauss a ((z : ℝ) - 1)) -
    (sampleGauss a ((z : ℝ) - 1) - sampleGauss a (z : ℝ))| ≤ _
  have h0 : (z : ℝ) = x + 2 := by dsimp [x]; ring
  have h1' : (z : ℝ) - 1 = x + 1 := by dsimp [x]; ring
  rw [h1', h0]
  change |(sampleGauss a x - sampleGauss a (x + 1)) -
    (sampleGauss a (x + 1) - sampleGauss a (x + 2))| ≤ _
  have he : (sampleGauss a x - sampleGauss a (x + 1)) -
      (sampleGauss a (x + 1) - sampleGauss a (x + 2)) =
      (sampleGauss a (x + 2) - sampleGauss a (x + 1)) -
        (sampleGauss a (x + 1) - sampleGauss a x) := by ring
  rw [he]
  exact gaussian_second_real a x

private def seamSet (c : ZMod N) : Finset (ZMod N) :=
  Finset.univ.filter fun j => ¬ (-(N : ℤ) < 2 * ((j - c).valMinAbs - 2))

private theorem seam_rep (c j : ZMod N) (hj : j ∈ seamSet c) :
    let lo := -(((N : ℤ) - 1) / 2)
    lo ≤ (j - c).valMinAbs ∧ (j - c).valMinAbs ≤ lo + 1 := by
  have hw := (Finset.mem_filter.mp hj).2
  have hb := (j - c).valMinAbs_mem_Ioc
  change -(N : ℤ) < (j - c).valMinAbs * 2 ∧ (j - c).valMinAbs * 2 ≤ (N : ℤ) at hb
  omega

private theorem seam_card (c : ZMod N) : (seamSet c).card ≤ 2 := by
  let lo := -(((N : ℤ) - 1) / 2)
  let V : Finset (ZMod N) := {c + (lo : ZMod N), c + ((lo + 1 : ℤ) : ZMod N)}
  have hsub : seamSet c ⊆ V := by
    intro j hj
    have hb := seam_rep c j hj
    change lo ≤ (j - c).valMinAbs ∧ (j - c).valMinAbs ≤ lo + 1 at hb
    have h : (j - c).valMinAbs = lo ∨ (j - c).valMinAbs = lo + 1 := by omega
    have hc : c + ((j - c).valMinAbs : ZMod N) = j := by rw [ZMod.coe_valMinAbs]; abel
    rcases h with h | h
    · rw [h] at hc
      rw [← hc]
      exact Finset.mem_insert_self _ _
    · rw [h] at hc
      rw [← hc]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
  apply (Finset.card_le_card hsub).trans
  simpa only [V, Finset.card_singleton] using
    Finset.card_insert_le (c + (lo : ZMod N)) ({c + ((lo + 1 : ℤ) : ZMod N)} : Finset (ZMod N))

private theorem seam_far (c j : ZMod N) (hj : j ∈ seamSet c) (hN : 6 ≤ N)
    (s : ℕ) (hs : s ≤ 2) :
    (N : ℝ) / 2 - 2 ≤ |((j - (s : ZMod N) - c).valMinAbs : ℝ)| := by
  let lo := -(((N : ℤ) - 1) / 2)
  let x : ℤ := (j - c).valMinAbs - (s : ℤ)
  have hx : (x : ZMod N) = j - (s : ZMod N) - c := by
    dsimp only [x]
    rw [Int.cast_sub, ZMod.coe_valMinAbs, Int.cast_natCast]
    abel
  have hb := seam_rep c j hj
  change lo ≤ (j - c).valMinAbs ∧ (j - c).valMinAbs ≤ lo + 1 at hb
  have hr : lo - 2 ≤ x ∧ x ≤ lo + 1 := by dsimp only [x]; omega
  have hab : (N : ℤ) - 4 ≤ 2 * |(j - (s : ZMod N) - c).valMinAbs| := by
    by_cases h : -(N : ℤ) < 2 * x
    · have he := signed_unique h (by dsimp only [lo] at *; omega) hx
      rw [he, abs_of_nonpos (by dsimp only [lo] at *; omega)]
      dsimp only [lo] at *
      omega
    · have hx' : ((x + (N : ℤ) : ℤ) : ZMod N) = j - (s : ZMod N) - c := by
        rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero, hx]
      have he := signed_unique (show -(N : ℤ) < 2 * (x + (N : ℤ)) by dsimp only [lo] at *; omega)
        (show 2 * (x + (N : ℤ)) ≤ N by omega) hx'
      rw [he, abs_of_nonneg (by dsimp only [lo] at *; omega)]
      dsimp only [lo] at *
      omega
  have hreal : (N : ℝ) - 4 ≤ 2 * |((j - (s : ZMod N) - c).valMinAbs : ℝ)| := by
    exact_mod_cast hab
  calc
    _ = ((N : ℝ) - 4) / 2 := by ring
    _ ≤ _ := (div_le_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using hreal)

private theorem seam_gauss (δ σ : ℝ) (ha : 0 ≤ δ / σ) (c j : ZMod N)
    (hj : j ∈ seamSet c) (hN : 6 ≤ N) (s : ℕ) (hs : s ≤ 2) :
    ‖gaussState δ σ c (j - (s : ZMod N))‖ ≤
      Real.sqrt ((gaussMass δ σ c)⁻¹) * sampleGauss (δ / σ) ((N : ℝ) / 2 - 2) := by
  rw [gaussState, Complex.norm_real, Real.norm_eq_abs, gauss_signed, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [sampleGauss, abs_of_nonneg (Real.exp_pos _).le]
  unfold sampleGauss
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff]
  have hN' : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have hnonneg : 0 ≤ (N : ℝ) / 2 - 2 := by linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg ha hnonneg)
    (mul_le_mul_of_nonneg_left (seam_far c j hj hN s hs) ha) 2
  simpa only [mul_pow, sq_abs] using hsq

private theorem seam_second (δ σ : ℝ) (ha : 0 ≤ δ / σ)
    (c j : ZMod N) (hj : j ∈ seamSet c) (hN : 6 ≤ N) :
    ‖clockSecond (gaussState δ σ c) j‖ ≤
      Real.sqrt ((gaussMass δ σ c)⁻¹) * (4 * sampleGauss (δ / σ) ((N : ℝ) / 2 - 2)) := by
  let b := Real.sqrt ((gaussMass δ σ c)⁻¹) * sampleGauss (δ / σ) ((N : ℝ) / 2 - 2)
  have h0 : ‖gaussState δ σ c j‖ ≤ b := by
    simpa only [Nat.cast_zero, sub_zero] using seam_gauss δ σ ha c j hj hN 0 (by decide)
  have h1 : ‖gaussState δ σ c (j - 1)‖ ≤ b := by
    simpa only [Nat.cast_one] using seam_gauss δ σ ha c j hj hN 1 (by decide)
  have h2 : ‖gaussState δ σ c (j - 1 - 1)‖ ≤ b := by
    have h := seam_gauss δ σ ha c j hj hN 2 (by decide)
    rwa [Nat.cast_ofNat, show j - (2 : ZMod N) = j - 1 - 1 by ring] at h
  let g := gaussState δ σ c
  calc
    _ ≤ ‖g (j - 1 - 1) - g (j - 1)‖ + ‖g (j - 1) - g j‖ := norm_sub_le _ _
    _ ≤ b + b + (b + b) := add_le_add
      ((norm_sub_le _ _).trans (add_le_add h2 h1)) ((norm_sub_le _ _).trans (add_le_add h1 h0))
    _ = _ := by dsimp only [b]; ring

/-- The squared cyclic second difference splits into a smooth interior
contribution and at most two exponentially small seam contributions. -/
theorem gauss_second_mesh (δ σ : ℝ) (ha : 0 ≤ δ / σ) (c : ZMod N) (hN : 6 ≤ N) :
    (∑ j, Complex.normSq (clockSecond (gaussState δ σ c) j)) ≤
      (Real.sqrt ((gaussMass δ σ c)⁻¹)) ^ 2 *
        ((N : ℝ) * (6 * (δ / σ) ^ 2) ^ 2 +
          2 * (4 * sampleGauss (δ / σ) ((N : ℝ) / 2 - 2)) ^ 2) := by
  classical
  let S := seamSet c
  let g := clockSecond (gaussState δ σ c)
  let b := Real.sqrt ((gaussMass δ σ c)⁻¹)
  let K := 6 * (δ / σ) ^ 2
  let J := 4 * sampleGauss (δ / σ) ((N : ℝ) / 2 - 2)
  have hsum (P : Finset (ZMod N)) {L : ℝ} (hL : 0 ≤ L)
      (hP : ∀ j ∈ P, ‖g j‖ ≤ L) : (∑ j ∈ P, Complex.normSq (g j)) ≤ (P.card : ℝ) * L ^ 2 := by
    calc
      _ ≤ ∑ _j ∈ P, L ^ 2 := Finset.sum_le_sum fun j hj => by
        rw [Complex.normSq_eq_norm_sq]
        exact (sq_le_sq₀ (norm_nonneg _) hL).mpr (hP j hj)
      _ = _ := by simp
  have hfar : (∑ j ∈ S, Complex.normSq (g j)) ≤ 2 * (b * J) ^ 2 :=
    (hsum S (by dsimp only [b,J,sampleGauss]; positivity)
      (fun j hj => seam_second δ σ ha c j hj hN)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast seam_card c) (sq_nonneg _))
  have hnear : (∑ j ∈ Sᶜ, Complex.normSq (g j)) ≤ (N : ℝ) * (b * K) ^ 2 := by
    have hcard : (Sᶜ : Finset (ZMod N)).card ≤ N := by
      simpa only [ZMod.card] using Finset.card_le_univ (Sᶜ : Finset (ZMod N))
    apply (hsum Sᶜ (by dsimp only [b, K]; positivity) ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _))
    intro j hj
    have hn := Finset.mem_compl.mp hj
    have hh : -(N : ℤ) < 2 * ((j - c).valMinAbs - 2) := by
      simpa only [S, seamSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hn
    exact gauss_second_interior δ σ c j hh
  change (∑ j, Complex.normSq (g j)) ≤ b ^ 2 * ((N : ℝ) * K ^ 2 + 2 * J ^ 2)
  rw [← Finset.sum_add_sum_compl S (fun j => Complex.normSq (g j))]
  exact (add_le_add hfar hnear).trans_eq (by ring)

/-- Uniform squared Gaussian transport budget for the finite clock. Its
two terms track the interior grid and the centered-coordinate seam. -/
noncomputable def meshMoveBudget (N : ℕ) (δ σ : ℝ) (m : ℤ) : ℝ :=
  (|(m : ℝ)| * (Real.pi ^ 3 / 24)) ^ 2 * ((2 * Real.exp 2) * (δ / σ) *
    ((N : ℝ) * (6 * (δ / σ) ^ 2) ^ 2 +
      2 * (4 * sampleGauss (δ / σ) ((N : ℝ) / 2 - 2)) ^ 2))

/-- The Fourier error certificate used by the physical split evolution
is bounded by the mesh budget uniformly at each Gaussian center. -/
theorem gauss_spectral_mesh (δ σ : ℝ) (c : ZMod N) (m : ℤ)
    (hδ : 0 < δ) (hσ : 0 < σ) (hlo : 2 ≤ σ / δ) (hhi : σ / δ ≤ N) (hN : 6 ≤ N) :
    (∑ k, (|(m : ℝ)| * |clockAngle k| ^ 3 / 6) ^ 2 *
      Complex.normSq (zmodQFT (gaussState δ σ c) k)) ≤ meshMoveBudget N δ σ m := by
  have hNrm := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr
    (gauss_norm c hδ hσ hlo hhi)
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ 2 * Real.exp 2 by positivity),
    Real.sq_sqrt (div_nonneg hδ.le hσ.le)] at hNrm
  apply (spectral_second_bound (gaussState δ σ c) m).trans
  unfold meshMoveBudget
  refine
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact (gauss_second_mesh δ σ (div_nonneg hδ.le hσ.le) c hN).trans
    (mul_le_mul_of_nonneg_right hNrm (by positivity))

/-- The physical Gaussian transport error with a resolved grid has a
mesh-controlled interior term and a separate contribution from the
periodic seam. -/
theorem gauss_transport_mesh (δ σ : ℝ) (c : ZMod N) (m : ℤ)
    (hδ : 0 < δ) (hσ : 0 < σ) (hlo : 2 ≤ σ / δ) (hhi : σ / δ ≤ N) (hN : 6 ≤ N) :
    (∑ j, Complex.normSq (clockEvolve δ ((m : ℝ) * δ) (gaussState δ σ c) j -
      gaussState δ σ (c + (m : ZMod N)) j)) ≤
      (|(m : ℝ)| * (Real.pi ^ 3 / 24)) ^ 2 * ((2 * Real.exp 2) * (δ / σ) *
        ((N : ℝ) * (6 * (δ / σ) ^ 2) ^ 2 +
          2 * (4 * sampleGauss (δ / σ) ((N : ℝ) / 2 - 2)) ^ 2)) := by
  simp_rw [← gauss_state_shift]
  exact (transport_error (gaussState δ σ c) m δ hδ.ne').trans
    (gauss_spectral_mesh δ σ c m hδ hσ hlo hhi hN)

end Qatlib.Papers.DiscreteClock22.MainResults
