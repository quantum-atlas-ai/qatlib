/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.FactorProduct

/-!
# Centering the differentiated DB-QITE products

Separating the ground phase before taking norms preserves the
infidelity factor in Eq. (196) of arXiv:2412.04554v2. This file
bounds each real product after subtracting its pure-phase part.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.FactorControl

open Matrix GroundFactor FactorBound FactorProduct
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {lam : ι → ℝ} {z : ι} {Δ : ℝ} {ψ : ι → ℂ} {t : ℝ}

private theorem phase_one (t x : ℝ) :
    ‖Complex.exp ((t:ℂ)*(Complex.I*(x:ℂ)))‖ = 1 := by
  rw [show (t:ℂ)*(Complex.I*(x:ℂ)) = ((t*x:ℝ):ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem term_zero (x t : ℝ) : ‖term x 0 t‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [mode, mode, pow_zero, pow_zero, one_mul, one_mul, phase_one, phase_one]
  norm_num

/-- A uniform zero-order bound on the component outside the ground phase. -/
theorem zero_bound (hg : DBQITEGround lam z Δ) (hψ : IsState ψ) (t : ℝ) :
    ‖g lam ψ t - (weight ψ z : ℂ) * phase 0 t‖ ≤ (1-weight ψ z) * 3 := by
  let f (i : ι) := (weight ψ i : ℂ) * term (lam i) 0 t
  have hz : f z = (weight ψ z : ℂ) * (phase 0 t - 1) := by
    simp [f, hg.zero, term, mode, phase]
  have hm := Finset.sum_erase_add (s := Finset.univ) (f := weight ψ) (Finset.mem_univ z)
  rw [sum_weight,hψ] at hm
  have hb : ‖∑ i ∈ Finset.univ.erase z, f i‖ ≤ (1-weight ψ z)*2 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.univ.erase z, weight ψ i * 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [show f i = (weight ψ i : ℂ) * term (lam i) 0 t from rfl, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (term_zero _ _) (weight_nonneg _ _)
      _ = _ := by rw [← Finset.sum_mul, eq_sub_of_add_eq hm]
  have he : g lam ψ t - (weight ψ z : ℂ) * phase 0 t =
      ((1-weight ψ z : ℝ) : ℂ) + ∑ i ∈ Finset.univ.erase z, f i := by
    have h := derivatives lam ψ 0 t
    rw [iteratedDeriv_zero, expansion, ite_eq_left rfl] at h
    change g lam ψ t = 1 + ∑ i, f i at h
    rw [h, ← Finset.sum_erase_add _ f (Finset.mem_univ z), hz, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (weight_le_one hψ z))]
  linarith

/-- Common factor for the centered and uncentered derivative bounds. -/
def scale (R : ℝ) : ℕ → ℝ
  | 0 => 3
  | n+1 => ((n:ℝ)+2)*R^n

private theorem one_le {R : ℝ} (hR : 1 ≤ R) (n : ℕ) : 1 ≤ scale R n := by
  cases n with
  | zero => norm_num [scale]
  | succ n =>
    rw [scale]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (one_le_pow₀ hR)

private theorem reference (ψ : ι → ℂ) (z : ι) (n : ℕ) (t : ℝ) :
    ‖(weight ψ z : ℂ) * phase n t‖ = weight ψ z := by
  rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg _ _)]

/-- The total derivative is bounded by the scale. The difference
from the pure ground phase also gains a factor of the infidelity. -/
theorem controls (hg : DBQITEGround lam z Δ) (hψ : IsState ψ)
    (ht : |t| * ‖diagHam lam‖ ≤ 1) (n : ℕ) :
    ‖iteratedDeriv n (g lam ψ) t - (weight ψ z : ℂ)*phase n t‖ ≤
        (1-weight ψ z) * scale ‖diagHam lam‖ n ∧
    ‖iteratedDeriv n (g lam ψ) t‖ ≤ scale ‖diagHam lam‖ n := by
  have he : ‖iteratedDeriv n (g lam ψ) t - (weight ψ z : ℂ)*phase n t‖ ≤
      (1-weight ψ z) * scale ‖diagHam lam‖ n := by
    cases n with
    | zero => rw [iteratedDeriv_zero,scale]; exact zero_bound hg hψ t
    | succ n => exact remainder hg hψ ht n
  refine ⟨he,(norm_le_norm_sub_add _ _).trans ((add_le_add he (reference ψ z n t).le).trans ?_)⟩
  nlinarith only [one_le hg.radius n, weight_nonneg ψ z]

/-- A real product of two derivatives differs from its ground term
by at most an explicit multiple of the infidelity. -/
theorem centered (hg : DBQITEGround lam z Δ) (hψ : IsState ψ)
    (ht : |t| * ‖diagHam lam‖ ≤ 1) (i j : ℕ) :
    let R := ‖diagHam lam‖
    let v := fun k => (weight ψ z : ℂ) * phase k t
    |entry lam ψ i j t - (v i * conj (v j)).re| ≤
      (1-weight ψ z) * (scale R i + 1) * scale R j := by
  intro R v
  let u := fun k => iteratedDeriv k (g lam ψ) t
  have h₁ := controls hg hψ ht i
  have h₂ := controls hg hψ ht j
  have he : u i * conj (u j) - v i * conj (v j) =
      (u i - v i) * conj (u j) + v i * conj (u j - v j) := by
    rw [map_sub]; ring
  change |(u i * conj (u j)).re - _| ≤ _
  rw [← Complex.sub_re, he]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  refine (add_le_add (mul_le_mul h₁.1 h₂.2 (norm_nonneg _) (by exact (norm_nonneg _).trans h₁.1))
    (mul_le_mul ((reference ψ z i t).le.trans (weight_le_one hψ z)) h₂.1
      (norm_nonneg _) zero_le_one)).trans_eq ?_
  unfold R
  ring

end Qatlib.Papers.ImagDBrak24.MainResults.FactorControl
