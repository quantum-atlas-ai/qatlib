/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Qatlib.Papers.DistTesting09.MainResults.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer sample and query budgets for the distribution uniformity test

Section 4 of arXiv:0907.3920v1 chooses its sample size on a cube-root scale.
An integer sample size and a common integer estimator budget retain this scale.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.DistTesting09.AmpEstimation

/-- An arbitrary real target cube at least 1000 has a positive rounded cube within the
lower and upper multiplicative window needed by the three source cases. -/
theorem ceil_cube_window (v : ℝ) (hv : 1000 ≤ v) :
    let x := v ^ (1/3 : ℝ)
    let M := ⌈x⌉₊
    0 < M ∧ v ≤ (M : ℝ)^3 ∧ 3*(M : ℝ)^3 ≤ 4*v := by
  dsimp only
  have hv₀ : 0 ≤ v := by linarith
  let x := v ^ (1/3 : ℝ)
  have hx₀ : 0 ≤ x := Real.rpow_nonneg hv₀ _
  have hcube : x^3 = v := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv₀]
    norm_num
  have hx₁ : 10 ≤ x := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 10) hx₀ (by decide : (3 : ℕ) ≠ 0)).mp
    rw [hcube]
    norm_num
    exact hv
  let M := ⌈x⌉₊
  have hCeil : x ≤ (M : ℝ) := Nat.le_ceil _
  have hUp := Nat.ceil_lt_add_one hx₀
  have hM : 0 < M := by
    exact_mod_cast (show 0 < (M : ℝ) by linarith)
  refine ⟨hM, ?_, ?_⟩
  · calc v = x^3 := hcube.symm
         _ ≤ _ := pow_le_pow_left₀ hx₀ hCeil 3
  · have hHi : (M : ℝ) ≤ (11/10 : ℝ)*x := by
      change (⌈x⌉₊ : ℝ) ≤ _
      linarith
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) M) hHi 3
    rw [mul_pow, hcube] at ht
    nlinarith only [ht, hv₀]

/-- In the original large-domain regime, choosing the least integer above the real
cube-root sample scale supplies the hypotheses of the rounded uniformity estimates. -/
theorem utest_integer_sample_window (N : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hNlarge : (2 : ℝ)^37 ≤ ε^14*(N : ℝ)) :
    let M := ⌈(32*(N : ℝ)/ε^4) ^ (1/3 : ℝ)⌉₊
    0 < M ∧ 32*(N : ℝ) ≤ ε^4*(M : ℝ)^3 ∧
      3*(ε^4*(M : ℝ)^3) ≤ 128*(N : ℝ) := by
  dsimp only
  have he₄ : 0 < ε^4 := pow_pos hε _
  have he₁₄ : ε^14 ≤ 1 := pow_le_one₀ hε.le hε1
  have he₄₁ : ε^4 ≤ 1 := pow_le_one₀ hε.le hε1
  have hN := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) N) he₁₄
  have hbig : 1000 ≤ 32*(N:ℝ)/ε^4 := by
    apply (le_div_iff₀ he₄).mpr
    norm_num at hNlarge
    linarith only [hN, hNlarge, he₄₁]
  have ⟨hm, hlo, hhi⟩ := ceil_cube_window _ hbig
  have hh := mul_le_mul_of_nonneg_left hhi he₄.le
  have hc : ε^4 * (4*(32*(N : ℝ)/ε^4)) = 128*(N : ℝ) := by
    field_simp [he₄.ne']
    ring
  rw [hc] at hh
  refine ⟨hm, ?_, ?_⟩
  · simpa only [mul_comm (ε^4)] using (div_le_iff₀ he₄).mp hlo
  · nlinarith only [hh]


/-- A common integer budget meets the uniform-estimation precision scale, bounds
the repeated collision contribution, and remains at the original cubic-root cost.
Here x is the cube root of the domain size, and L is the fixed repetition count. -/
theorem utest_common_cubic_budget (N M L : ℕ) (ε x : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hx1 : 1 ≤ x) (hx3 : x^3 = (N : ℝ))
    (hMl : 32*(N : ℝ) ≤ ε^4*(M : ℝ)^3)
    (hMu : 3*(ε^4*(M : ℝ)^3) ≤ 128*(N : ℝ))
    (hLarge : 96*(L : ℝ)/ε^4 ≤ x) :
    let base := (M : ℝ)/(N : ℝ)
    let K := max 4 ⌈2304*(L : ℝ)/(ε^2*Real.sqrt base)⌉₊
    0 < base ∧ 4 ≤ K ∧
      2304*(L : ℝ)/(ε^2*Real.sqrt base) ≤ (K : ℝ) ∧
      (L : ℝ) * ((M : ℝ)^2/(N : ℝ)) ≤ 1/6 ∧
      ((L*(M+K) : ℕ) : ℝ) ≤ ((L : ℝ)*(4/ε^2+2304*(L : ℝ)/ε^2+4))*x := by
  dsimp only
  have hx : 0 < x := by linarith
  have hN : 0 < (N : ℝ) := by rw [← hx3]; positivity
  have he₂ : 0 < ε^2 := pow_pos hε _
  have he₂₁ : ε^2 ≤ 1 := pow_le_one₀ hε.le hε1
  have he₄₁ : ε^4 ≤ 1 := pow_le_one₀ hε.le hε1
  have hlo : x ≤ (M : ℝ) := by
    apply (pow_le_pow_iff_left₀ hx.le (Nat.cast_nonneg M) (by decide : (3:ℕ) ≠ 0)).mp
    rw [hx3]
    have h := mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg (α := ℝ) M) 3) he₄₁
    linarith only [h, hMl, hN]
  have hhi : (M : ℝ) ≤ 4/ε^2*x := by
    have hmid : ε^2*(M:ℝ) ≤ 4*x := by
      apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ ε^2*(M:ℝ))
          (by positivity : 0 ≤ (4:ℝ)*x) (by decide : (3:ℕ) ≠ 0)).mp
      have ht := mul_le_of_le_one_left
        (mul_nonneg (pow_nonneg hε.le 4) (pow_nonneg (Nat.cast_nonneg (α := ℝ) M) 3)) he₂₁
      nlinarith only [ht, hMu, hN, hx3]
    calc
      _ ≤ (4*x)/ε^2 := (le_div_iff₀ he₂).mpr (by simpa only [mul_comm] using hmid)
      _ = _ := by ring
  let b := (M : ℝ)/(N : ℝ)
  have hb : 0 < b := div_pos (hx.trans_le hlo) hN
  have hbb : (1/x)^2 ≤ b := by
    dsimp [b]
    rw [← hx3]
    field_simp [hx.ne']
    exact hlo
  have hrec : 1 / Real.sqrt b ≤ x := by
    have hh := Real.sqrt_le_sqrt hbb
    rw [Real.sqrt_sq (by positivity)] at hh
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hb)).mpr
    simpa only [mul_comm] using (div_le_iff₀ hx).mp hh
  let t := 2304*(L : ℝ)/(ε^2*Real.sqrt b)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ (2304*(L : ℝ)/ε^2)*x := by
    calc
      _ = (2304*(L : ℝ)/ε^2) * (1/Real.sqrt b) := by dsimp [t]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrec (by positivity)
  let K := max 4 ⌈t⌉₊
  have hk₄ : 4 ≤ K := le_max_left _ _
  have hklo : t ≤ (K : ℝ) := (Nat.le_ceil t).trans (by
    exact_mod_cast (le_max_right 4 ⌈t⌉₊))
  have hkhi : (K : ℝ) ≤ (2304*(L : ℝ)/ε^2+4)*x := by
    dsimp [K]
    rw [Nat.cast_max]
    apply max_le
    · have haux := mul_nonneg (show 0 ≤ 2304*(L : ℝ)/ε^2 by positivity) hx.le
      norm_num
      nlinarith only [haux,hx1]
    · have hc := Nat.ceil_lt_add_one ht
      have haux := mul_nonneg (show 0 ≤ 2304*(L : ℝ)/ε^2 by positivity) hx.le
      nlinarith only [hc,ht',hx1]
  have hcol : (L : ℝ)*((M:ℝ)^2/(N:ℝ)) ≤ 1/6 := by
    have hM2 := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) M) hhi 2
    have hc : (L : ℝ) * ((4/ε^2*x)^2/(N : ℝ)) = (16*(L : ℝ)/ε^4)/x := by
      rw [← hx3]
      field_simp [hε.ne', hx.ne']
      ring
    calc
      _ ≤ (L : ℝ) * ((4/ε^2*x)^2/(N : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hM2 hN.le) (Nat.cast_nonneg L)
      _ = _ := hc
      _ ≤ _ := by
        apply (div_le_iff₀ hx).mpr
        calc
          _ = (1/6 : ℝ) * (96*(L : ℝ)/ε^4) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hLarge (by norm_num)
  refine ⟨hb,hk₄,hklo,hcol,?_⟩
  change ((L*(M+K) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul, Nat.cast_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
  nlinarith only [hhi,hkhi]

/-- For fixed accuracy and repetition parameters, the rounded uniformity test's
three domain-size requirements hold beyond an explicit integer cutoff. -/
theorem utest_eventual_parameters (ε a : ℝ) (L : ℕ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ cutoff : ℕ, ∀ N : ℕ, cutoff ≤ N →
      let x := (N : ℝ) ^ (1/3:ℝ)
      1 ≤ x ∧ x^3 = (N:ℝ) ∧
      (2:ℝ)^37 ≤ ε^14*(N:ℝ) ∧
      96*(L:ℝ)/ε^4 ≤ x ∧
      8*a^2 ≤ (⌈(32*(N:ℝ)/ε^4)^(1/3:ℝ)⌉₊ : ℝ) := by
  let d := max (1:ℝ) (max (96*(L:ℝ)/ε^4) (8*a^2))
  let threshold := max ((2:ℝ)^37/ε^14) (d^3)
  refine ⟨⌈threshold⌉₊, ?_⟩
  intro N hN
  dsimp only
  let x := (N:ℝ)^(1/3:ℝ)
  have hb : threshold ≤ (N:ℝ) := (Nat.le_ceil threshold).trans (Nat.cast_le.mpr hN)
  have hd : 1 ≤ d := le_max_left _ _
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx3 : x^3 = (N:ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (α:=ℝ) N)]
    norm_num
  have hdx : d ≤ x := by
    by_contra! h
    have ht : d^3 ≤ (N:ℝ) := (le_max_right _ _).trans hb
    exact (not_lt_of_ge (ht.trans hx3.symm.le)) (pow_lt_pow_left₀ h hx (by decide : 3 ≠ 0))
  have hcut : (2:ℝ)^37 / ε^14 ≤ (N:ℝ) := (le_max_left _ _).trans hb
  have hsize : (2:ℝ)^37 ≤ ε^14*(N:ℝ) := by
    simpa only [mul_comm (ε^14)] using (div_le_iff₀ (pow_pos hε 14)).mp hcut
  have hNscale : (N:ℝ) ≤ 32*(N:ℝ)/ε^4 := by
    apply (le_div_iff₀ (pow_pos hε 4)).mpr
    have hε4 := pow_le_one₀ hε.le hε1 (n := 4)
    nlinarith only [mul_le_mul_of_nonneg_left hε4 (Nat.cast_nonneg (α:=ℝ) N), Nat.cast_nonneg (α:=ℝ) N]
  have hxM : x ≤ (⌈(32*(N:ℝ)/ε^4)^(1/3:ℝ)⌉₊ : ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hNscale (by positivity)).trans (Nat.le_ceil _)
  refine ⟨hd.trans hdx,hx3,hsize,?_,?_⟩
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans hdx)
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (hdx.trans hxM))

end Qatlib.Papers.DistTesting09.AmpEstimation
