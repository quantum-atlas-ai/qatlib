/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic convergence of noisy power iteration

[ChenGilyenDeWolf2024], Theorem 4.1, analyzes the normalized noisy power method.
We use coordinates split along the leading eigenvector and its orthogonal
complement, with an ℓ₂ product norm and a continuous linear map for the
complementary block. Taking the complementary space to be Euclidean gives
the paper's norm on vectors. The convergence estimates are conditional on the
initial angle and deterministic error bounds. Theorem 4.5 also requires a
quantum circuit for generating those errors.

Source: [arXiv:2405.14765v2](https://arxiv.org/abs/2405.14765v2).
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.QTopEigenvec24.MainResults.NoisyPowerConvergence

variable {E : Type*} [NormedAddCommGroup E]

/-- Coordinates along a unit leading eigenvector and in its orthogonal complement,
with the ℓ₂ product norm. -/
abbrev SplitVector (E : Type*) := WithLp 2 (ℂ × E)

/-- A normalized input with tangent bounded by `t` has leading magnitude at least
`1 / sqrt (1 + t²)`. -/
private theorem leading_lower_bound (x : SplitVector E) {t : ℝ}
    (ht : 0 ≤ t) (hx : ‖x‖ = 1) (hangle : ‖x.snd‖ ≤ t * ‖x.fst‖) :
    1 ≤ Real.sqrt (1 + t ^ 2) * ‖x.fst‖ := by
  have hsq := WithLp.prod_norm_sq_eq_of_L2 x
  rw [hx] at hsq
  have htail := (sq_le_sq₀ (norm_nonneg x.snd) (mul_nonneg ht (norm_nonneg x.fst))).2 hangle
  apply (sq_le_sq₀ zero_le_one (by positivity)).1
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith

/-- For a unit vector, a bound on its tangent angle gives the quadratic
loss of absolute overlap used by the noisy power method. -/
theorem overlap_of_tangent_bound (x : SplitVector E) {ε : ℝ}
    (hx : ‖x‖ = 1) (hangle : ‖x.snd‖ ≤ ε * ‖x.fst‖) :
    1 - ε ^ 2 / 2 ≤ ‖x.fst‖ := by
  have hsq := WithLp.prod_norm_sq_eq_of_L2 x
  rw [hx] at hsq
  have ha : ‖x.fst‖ ≤ 1 := by nlinarith [norm_nonneg x.fst, sq_nonneg ‖x.snd‖]
  have htail := (sq_le_sq₀ (norm_nonneg x.snd)
    ((norm_nonneg x.snd).trans hangle)).2 hangle
  have hfactor : 2 * ‖x.fst‖ ^ 2 ≤ 1 + ‖x.fst‖ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 2 * ‖x.fst‖ + 1 by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hfactor (sq_nonneg ε)
  have hsign : 0 < 1 + ‖x.fst‖ := by positivity
  apply le_of_mul_le_mul_right _ hsign
  nlinarith

variable [NormedSpace ℂ E]

/-- The matrix-product step in leading-eigenvector coordinates, with additive noise. -/
def noisyProduct (lam : ℂ) (B : E →L[ℂ] E) (x e : SplitVector E) : SplitVector E :=
  WithLp.toLp 2 (lam * x.fst + e.fst, B x.snd + e.snd)

/-- Divide the noisy matrix product by its ℓ₂ product norm. -/
noncomputable def noisyPowerStep (lam : ℂ) (B : E →L[ℂ] E)
    (x e : SplitVector E) : SplitVector E :=
  (↑(‖noisyProduct lam B x e‖⁻¹) : ℂ) • noisyProduct lam B x e

/-- With eigengap `‖lam‖ - β > 0` and the stated bounds on the norm and
leading coordinate of the error, the next iterate is a unit vector and its
tangent satisfies an affine contraction with fixed point `ε / 2`. -/
theorem noisy_power_step_tangent (lam : ℂ) (B : E →L[ℂ] E)
    (x e : SplitVector E) {β ε t : ℝ}
    (hB : ‖B‖ ≤ β) (hgap : β < ‖lam‖)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (ht : 0 ≤ t)
    (hx : ‖x‖ = 1) (hangle : ‖x.snd‖ ≤ t * ‖x.fst‖)
    (hnoise : ‖e‖ ≤ ε * (‖lam‖ - β) / 5)
    (hlead : ‖e.fst‖ ≤ (‖lam‖ - β) * ‖x.fst‖ / 5) :
    ‖noisyPowerStep lam B x e‖ = 1 ∧
      ‖(noisyPowerStep lam B x e).snd‖ ≤
        ((1 - (‖lam‖ - β) / (2 * ‖lam‖)) * t +
          (‖lam‖ - β) / (2 * ‖lam‖) * (ε / 2)) *
          ‖(noisyPowerStep lam B x e).fst‖ := by
  let L := ‖lam‖
  let γ := L - β
  let a := ‖x.fst‖
  let b := ‖x.snd‖
  let y := noisyProduct lam B x e
  have hβ : 0 ≤ β := (norm_nonneg B).trans hB
  have hL : 0 < L := hβ.trans_lt hgap
  have hγ : 0 < γ := sub_pos.mpr hgap
  have hγL : γ ≤ L := sub_le_self _ hβ
  have hden : 0 < L - γ / 5 := by linarith
  have ha : 0 < a := by
    have h := leading_lower_bound x ht hx hangle
    exact pos_of_mul_pos_right (zero_lt_one.trans_le h) (Real.sqrt_nonneg _)
  have hunit : 1 ≤ a + b := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 x
    rw [hx] at hsq
    change (1 : ℝ) ^ 2 = a ^ 2 + b ^ 2 at hsq
    apply (sq_le_sq₀ zero_le_one (show 0 ≤ a + b by positivity)).1
    nlinarith [mul_nonneg ha.le (norm_nonneg x.snd)]
  have hlead' : (L - γ / 5) * a ≤ ‖y.fst‖ := by
    have h := norm_sub_norm_le (lam * x.fst) (-e.fst)
    rw [norm_mul, norm_neg, sub_neg_eq_add] at h
    change L * a - ‖e.fst‖ ≤ ‖y.fst‖ at h
    change ‖e.fst‖ ≤ γ * a / 5 at hlead
    linarith
  have hy : 0 < ‖y‖ := by
    have hpos : 0 < ‖y.fst‖ :=
      (mul_pos hden ha).trans_le hlead'
    have hsq := WithLp.prod_norm_sq_eq_of_L2 y
    by_contra! h
    have hz := le_antisymm h (norm_nonneg y)
    rw [hz] at hsq
    nlinarith [sq_pos_of_pos hpos, sq_nonneg ‖y.snd‖]
  have he : ‖e.snd‖ ≤ ‖e‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖e.fst‖]
  have htail : ‖y.snd‖ ≤ β * b + ε * γ / 5 := by
    calc
      ‖y.snd‖ ≤ ‖B x.snd‖ + ‖e.snd‖ := norm_add_le _ _
      _ ≤ β * b + ε * γ / 5 :=
        add_le_add ((B.le_opNorm x.snd).trans
          (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) (he.trans hnoise)
  let r := 1 - γ / (2 * L)
  let q := γ / (2 * L)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by
    dsimp [r]
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hcoeff : β + ε * γ / 5 ≤ (L - γ / 5) * r := by
    have hεγ : ε * γ ≤ γ / 2 := by
      linarith [mul_le_mul_of_nonneg_right hε' hγ.le]
    have hmain : β + ε * γ / 5 ≤ L - γ / 5 - γ / 2 := by
      linarith [show γ = L - β by rfl]
    calc
      _ ≤ L - γ / 5 - γ / 2 := hmain
      _ ≤ _ := by
        dsimp [r]
        field_simp [ne_of_gt hL]
        nlinarith [sq_nonneg γ]
  have hfloor : ε * γ / 5 ≤ (L - γ / 5) * (q * (ε / 2)) := by
    dsimp [q]
    field_simp [ne_of_gt hL]
    nlinarith [mul_nonneg hε (mul_nonneg hγ.le (sub_nonneg.mpr hγL))]
  have hbound : ‖y.snd‖ ≤ (r * t + q * (ε / 2)) * ‖y.fst‖ := by
    have hbudget := mul_le_mul_of_nonneg_left hunit
      (show 0 ≤ ε * γ / 5 by positivity)
    have hcoeff' := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg x.snd)
    have hfloor' := mul_le_mul_of_nonneg_right hfloor ha.le
    have ht' := mul_le_mul_of_nonneg_left hangle
      (show 0 ≤ (L - γ / 5) * r by positivity)
    change (L - γ / 5) * r * b ≤ (L - γ / 5) * r * (t * a) at ht'
    change (β + ε * γ / 5) * b ≤ (L - γ / 5) * r * b at hcoeff'
    calc
      ‖y.snd‖ ≤ (β + ε * γ / 5) * b + ε * γ / 5 * a := by
        nlinarith only [htail, hbudget]
      _ ≤ (r * t + q * (ε / 2)) * ((L - γ / 5) * a) := by
        nlinarith only [hcoeff', hfloor', ht']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlead' (by positivity)
  have hinv : ‖(↑(‖y‖⁻¹) : ℂ)‖ = ‖y‖⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy.le)]
  constructor
  · change ‖(↑(‖y‖⁻¹) : ℂ) • y‖ = 1
    rw [norm_smul, hinv, inv_mul_cancel₀ (ne_of_gt hy)]
  · change ‖(↑(‖y‖⁻¹) : ℂ) • y.snd‖ ≤
      (r * t + q * (ε / 2)) * ‖(↑(‖y‖⁻¹) : ℂ) • y.fst‖
    rw [norm_smul, norm_smul, hinv, mul_left_comm (r * t + q * (ε / 2))]
    exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hy.le)

/-- The trajectory of normalized noisy power iteration with a supplied error vector
at each step. -/
noncomputable def noisyPowerIterate (lam : ℂ) (B : E →L[ℂ] E)
    (x : SplitVector E) (error : ℕ → SplitVector E) : ℕ → SplitVector E
  | 0 => x
  | k + 1 => noisyPowerStep lam B (noisyPowerIterate lam B x error k) (error k)

/-- Uniform absolute error bounds preserve normalization and bound the tangent after
`n` steps by geometric interpolation between its initial bound and `ε / 2`. -/
theorem noisy_power_iterate_tangent (lam : ℂ) (B : E →L[ℂ] E)
    (x : SplitVector E) (error : ℕ → SplitVector E) (n : ℕ) {β ε T : ℝ}
    (hB : ‖B‖ ≤ β) (hgap : β < ‖lam‖)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (hT : ε / 2 ≤ T)
    (hx : ‖x‖ = 1) (hangle : ‖x.snd‖ ≤ T * ‖x.fst‖)
    (hnoise : ∀ k < n, ‖error k‖ ≤ ε * (‖lam‖ - β) / 5)
    (hlead : ∀ k < n, ‖(error k).fst‖ ≤ (‖lam‖ - β) / (5 * Real.sqrt (1 + T ^ 2))) :
    let r := 1 - (‖lam‖ - β) / (2 * ‖lam‖)
    let z := noisyPowerIterate lam B x error n
    ‖z‖ = 1 ∧ ‖z.snd‖ ≤ (r ^ n * T + (1 - r ^ n) * (ε / 2)) * ‖z.fst‖ := by
  let r := 1 - (‖lam‖ - β) / (2 * ‖lam‖)
  let c (k : ℕ) := r ^ k * T + (1 - r ^ k) * (ε / 2)
  have hβ : 0 ≤ β := (norm_nonneg B).trans hB
  have hL : 0 < ‖lam‖ := hβ.trans_lt hgap
  have hr₀ : 0 ≤ r := by
    dsimp [r]
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hr₁ : r ≤ 1 :=
    sub_le_self _ (div_nonneg (sub_nonneg.mpr hgap.le) (by positivity))
  have hT₀ : 0 ≤ T := by linarith
  change ‖noisyPowerIterate lam B x error n‖ = 1 ∧
    ‖(noisyPowerIterate lam B x error n).snd‖ ≤ c n * ‖(noisyPowerIterate lam B x error n).fst‖
  induction n with
  | zero => simpa [noisyPowerIterate, c] using And.intro hx hangle
  | succ k ih =>
    obtain ⟨hz, hang⟩ := ih
      (fun j hj => hnoise j (Nat.lt_succ_of_lt hj))
      (fun j hj => hlead j (Nat.lt_succ_of_lt hj))
    let z := noisyPowerIterate lam B x error k
    have hpow : r ^ k ≤ 1 := pow_le_one₀ hr₀ hr₁
    have hc₀ : 0 ≤ c k := by dsimp [c]; positivity
    have hc₁ : c k ≤ T := by
      dsimp [c]
      nlinarith [mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr hpow)]
    have hlower := leading_lower_bound z hT₀ hz <|
      hang.trans (mul_le_mul_of_nonneg_right hc₁ (norm_nonneg _))
    have hsqrt : 0 < Real.sqrt (1 + T ^ 2) := Real.sqrt_pos.2 (by positivity)
    have herr : ‖(error k).fst‖ ≤ (‖lam‖ - β) * ‖z.fst‖ / 5 := by
      refine (hlead k (Nat.lt_succ_self k)).trans ?_
      apply (div_le_iff₀ (show 0 < 5 * Real.sqrt (1 + T ^ 2) by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_left hlower (sub_nonneg.mpr hgap.le)]
    have hstep := noisy_power_step_tangent lam B z (error k) hB hgap hε hε' hc₀ hz hang
      (hnoise k (Nat.lt_succ_self k)) herr
    have hrec : r * c k + (‖lam‖ - β) / (2 * ‖lam‖) * (ε / 2) = c (k + 1) := by
      have hrate : (‖lam‖ - β) / (2 * ‖lam‖) = 1 - r := by dsimp [r]; ring
      rw [hrate]
      simp only [c, pow_succ]
      ring
    change ‖noisyPowerStep lam B z (error k)‖ = 1 ∧
      ‖(noisyPowerStep lam B z (error k)).snd‖ ≤ c (k + 1) * ‖(noisyPowerStep lam B z (error k)).fst‖
    rw [← hrec]
    exact hstep

/-- An exponential iteration budget suffices for the overlap target of
[ChenGilyenDeWolf2024], Theorem 4.1, conditional on a unit initial vector and
the uniform error bounds. The dimension enters through the initial tangent bound. -/
theorem noisy_power_iterate_overlap (lam : ℂ) (B : E →L[ℂ] E)
    (x : SplitVector E) (error : ℕ → SplitVector E) (n : ℕ) {β ε T : ℝ}
    (hB : ‖B‖ ≤ β) (hgap : β < ‖lam‖)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (hT : ε / 2 ≤ T)
    (hx : ‖x‖ = 1) (hangle : ‖x.snd‖ ≤ T * ‖x.fst‖)
    (hnoise : ∀ k < n, ‖error k‖ ≤ ε * (‖lam‖ - β) / 5)
    (hlead : ∀ k < n, ‖(error k).fst‖ ≤ (‖lam‖ - β) / (5 * Real.sqrt (1 + T ^ 2)))
    (hsteps : T * Real.exp (-(n : ℝ) * ((‖lam‖ - β) / (2 * ‖lam‖))) ≤ ε / 2) :
    ‖noisyPowerIterate lam B x error n‖ = 1 ∧
      1 - ε ^ 2 / 2 ≤ ‖(noisyPowerIterate lam B x error n).fst‖ := by
  let q := (‖lam‖ - β) / (2 * ‖lam‖)
  have hβ := (norm_nonneg B).trans hB
  have hL : 0 < ‖lam‖ := hβ.trans_lt hgap
  have hr₀ : 0 ≤ 1 - q := by
    dsimp [q]
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hgeom : (1 - q) ^ n ≤ Real.exp (-(n : ℝ) * q) := by
    have hbase : 1 - q ≤ Real.exp (-q) := by
      simpa only [sub_eq_neg_add] using Real.add_one_le_exp (-q)
    rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hr₀ hbase _
  obtain ⟨hnorm, htan⟩ := noisy_power_iterate_tangent lam B x error n
    hB hgap hε hε' hT hx hangle hnoise hlead
  refine ⟨hnorm, overlap_of_tangent_bound _ hnorm (htan.trans ?_)⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change (1 - q) ^ n * T + (1 - (1 - q) ^ n) * (ε / 2) ≤ ε
  have hexp : Real.exp (-(n : ℝ) * q) * T ≤ ε / 2 := by
    rw [mul_comm (Real.exp (-(n : ℝ) * q)) T]
    exact hsteps
  have hdecay := (mul_le_mul_of_nonneg_right hgeom (show 0 ≤ T by linarith)).trans hexp
  nlinarith [mul_nonneg (pow_nonneg hr₀ n) hε]

/-- The initial overlap, uniform noise thresholds, and logarithmic iteration
budget of [ChenGilyenDeWolf2024], Theorem 4.1, imply the deterministic overlap
guarantee. The lower bound on the initial overlap is an input assumption. -/
theorem noisy_power_iterate_overlap_of_dimension (lam : ℂ) (B : E →L[ℂ] E)
    (x : SplitVector E) (error : ℕ → SplitVector E) (n d : ℕ) {β ε : ℝ}
    (hd : 0 < d) (hB : ‖B‖ ≤ β) (hgap : β < ‖lam‖)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hx : ‖x‖ = 1)
    (hinit : 1 / (10 * Real.sqrt d) ≤ ‖x.fst‖)
    (hnoise : ∀ k < n, ‖error k‖ ≤ ε * (‖lam‖ - β) / 5)
    (hlead : ∀ k < n, ‖(error k).fst‖ ≤ (‖lam‖ - β) / (50 * Real.sqrt d))
    (hsteps : 10 * ‖lam‖ / (‖lam‖ - β) * Real.log (20 * d / ε) ≤ n) :
    ‖noisyPowerIterate lam B x error n‖ = 1 ∧
      1 - ε ^ 2 / 2 ≤ ‖(noisyPowerIterate lam B x error n).fst‖ := by
  let s := 10 * Real.sqrt d
  let T := Real.sqrt (s ^ 2 - 1)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt : 1 ≤ Real.sqrt d := by
    simpa using Real.sqrt_le_sqrt hd'
  have hs : 10 ≤ s := by dsimp [s]; linarith
  have hspos : 0 < s := by linarith
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hT2 : T ^ 2 = s ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hTε : ε / 2 ≤ T := by
    apply (sq_le_sq₀ (by positivity) hT).1
    rw [hT2]
    nlinarith [sq_nonneg (s - 10), (sq_le_sq₀ hε.le (by norm_num)).2 hε']
  have hangle : ‖x.snd‖ ≤ T * ‖x.fst‖ := by
    have hinit' : 1 ≤ s * ‖x.fst‖ := by
      simpa only [mul_comm] using (div_le_iff₀ hspos).1 hinit
    have hinit2 := (sq_le_sq₀ zero_le_one (by positivity)).2 hinit'
    have hsq := WithLp.prod_norm_sq_eq_of_L2 x
    rw [hx] at hsq
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hT (norm_nonneg _))).1
    rw [mul_pow, hT2]
    rw [mul_pow] at hinit2
    nlinarith
  have hdenom : 5 * Real.sqrt (1 + T ^ 2) = 50 * Real.sqrt d := by
    rw [hT2, show 1 + (s ^ 2 - 1) = s ^ 2 by ring, Real.sqrt_sq hspos.le]
    dsimp [s]
    ring
  have hTle : T ≤ 10 * d := by
    have hTs : T ≤ s := by
      rw [← sq_le_sq₀ hT hspos.le, hT2]
      linarith
    have hdroot : Real.sqrt d ≤ d := by
      have hd₀ : (0 : ℝ) ≤ d := by positivity
      apply (Real.sqrt_le_left hd₀).2
      nlinarith [mul_le_mul_of_nonneg_right hd' hd₀]
    exact hTs.trans (mul_le_mul_of_nonneg_left hdroot (by norm_num))
  refine noisy_power_iterate_overlap lam B x error n hB hgap hε.le hε' hTε hx hangle
    hnoise (by simpa only [hdenom] using hlead) ?_
  let q := (‖lam‖ - β) / (2 * ‖lam‖)
  have hγ : 0 < ‖lam‖ - β := sub_pos.mpr hgap
  have hL : 0 < ‖lam‖ := ((norm_nonneg B).trans hB).trans_lt hgap
  have hq : 0 < q := by dsimp [q]; positivity
  have harg : 0 < 20 * (d : ℝ) / ε := by positivity
  have hlog : 0 ≤ Real.log (20 * (d : ℝ) / ε) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hε]
    linarith
  have hscale : (10 * ‖lam‖ / (‖lam‖ - β)) * q = 5 := by
    dsimp [q]
    field_simp [ne_of_gt hγ, ne_of_gt hL]
    ring
  have hlogbudget : Real.log (20 * (d : ℝ) / ε) ≤ n * q := by
    have hb := mul_le_mul_of_nonneg_right hsteps hq.le
    rw [mul_right_comm, hscale] at hb
    linarith
  have hexp : Real.exp (-(n : ℝ) * q) ≤ (20 * (d : ℝ) / ε)⁻¹ := by
    rw [← Real.exp_log harg, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    rw [neg_mul]
    exact neg_le_neg hlogbudget
  have hbound : (10 * (d : ℝ)) * (20 * (d : ℝ) / ε)⁻¹ = ε / 2 := by
    have hd₀ : (d : ℝ) ≠ 0 := by positivity
    field_simp [hd₀, hε.ne']
    ring
  calc
    T * Real.exp (-(n : ℝ) * q) ≤ (10 * (d : ℝ)) * (20 * (d : ℝ) / ε)⁻¹ :=
      mul_le_mul hTle hexp (Real.exp_nonneg _) (by positivity)
    _ = ε / 2 := hbound

end Qatlib.Papers.QTopEigenvec24.MainResults.NoisyPowerConvergence
