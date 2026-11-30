/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WeldedTree26.MainResults.SourceModel
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From recorded paths to a conditional query lower bound

These estimates isolate the analytic and arithmetic steps of
[CarolanChildsCoudronGilani2026], Theorem 4.3
([arXiv:2609.26712v1](https://arxiv.org/abs/2609.26712v1)).
The recorded-path spectral bound, color-word leakage, and output verification error
are inputs. The paper's oracle, database, and verifier are outside this model.
-/

public section

namespace Qatlib.Papers.WeldedTree26.MainResults

open Qatlib.Papers.WeldedTree26.MainResults

/-- A unit final state with leakage at most `ε` contributes at most `(ε + ρ)²` recorded
path probability, where `ρ` bounds the spectral norm of recording on the color-word
subspace. An additive verification error `v` transfers the estimate to output success. -/
theorem path_success_le_of_recording
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L : Submodule ℂ H) [L.HasOrthogonalProjection] (Γ : H →L[ℂ] H)
    (hΓ : ‖Γ‖ ≤ 1) (ψ : H) (hψ : ‖ψ‖ = 1)
    {p v ε ρ : ℝ} (hleak : ‖ψ - L.starProjection ψ‖ ≤ ε)
    (hrecord : ‖Γ.comp L.starProjection‖ ≤ ρ) (hout : p ≤ ‖Γ ψ‖ ^ 2 + v) :
    p ≤ v + (ε + ρ) ^ 2 := by
  have hrest : ‖Γ (ψ - L.starProjection ψ)‖ ≤ ε := by
    have h := Γ.le_of_opNorm_le hΓ (ψ - L.starProjection ψ)
    exact (by simpa only [one_mul] using h : ‖Γ (ψ - L.starProjection ψ)‖ ≤
      ‖ψ - L.starProjection ψ‖).trans hleak
  have hmain : ‖Γ (L.starProjection ψ)‖ ≤ ρ := by
    simpa [hψ] using (Γ.comp L.starProjection).le_of_opNorm_le hrecord ψ
  have h : ‖Γ ψ‖ ≤ ε + ρ := calc
    ‖Γ ψ‖ = ‖Γ (ψ - L.starProjection ψ) + Γ (L.starProjection ψ)‖ := by
      rw [← map_add, sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hrest hmain)
  linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]

/-- Uniform bounds on the verifier error and the two amplitude terms in (95) yield the
explicit constant `A + (B + C)²` in (96). The bounds are required on every size and query
count in the supplied regime, with the same three constants. -/
theorem path_success_le_sixth_power
    (p : ℕ → ℕ → ℝ) (regime : ℕ → ℕ → Prop)
    (v Δ : ℕ → ℕ → ℝ) {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hv : ∀ n q, regime n q → v n q ≤ A * (q : ℝ) ^ 3 * paperN n ^ (-(1 / 2 : ℝ)))
    (hΔ : ∀ n q, regime n q → Δ n q ≤ B * (q : ℝ) ^ 2 * paperN n ^ (-(1 / 2 : ℝ)))
    (hΔ₀ : ∀ n q, regime n q → 0 ≤ Δ n q)
    (hp : ∀ n q, regime n q → p n q ≤ v n q +
      (Δ n q + C * q * pathS n q ^ 2 * paperN n ^ (-(1 / 4 : ℝ))) ^ 2) :
    ∀ n q, 1 ≤ q → regime n q → p n q ≤
      (A + (B + C) ^ 2) * ((n : ℝ) + 2) ^ 4 * (q : ℝ) ^ 6 /
        paperN n ^ (1 / 2 : ℝ) := by
  intro n q hq hreg
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN := paperN_one_le n
  have hNpos := paperN_pos n
  let R := ((n : ℝ) + 2) ^ 2 * (q : ℝ) ^ 3
  have hqR : (q : ℝ) ^ 3 ≤ R := by
    dsimp [R]
    exact le_mul_of_one_le_left (by positivity)
      (by nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n])
  have hR : 1 ≤ R := le_trans (one_le_pow₀ hq') hqR
  have hq₂ : (q : ℝ) ^ 2 ≤ R := by
    calc
      _ ≤ (q : ℝ) ^ 3 := by simpa [pow_succ] using
        (le_mul_of_one_le_right (sq_nonneg (q : ℝ)) hq')
      _ ≤ R := hqR
  have hquarter : paperN n ^ (-(1 / 2 : ℝ)) ≤ paperN n ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  let w := paperN n ^ (-(1 / 4 : ℝ))
  have hw : 0 ≤ w := Real.rpow_nonneg hNpos.le _
  have hw₂ : w ^ 2 = paperN n ^ (-(1 / 2 : ℝ)) := by
    dsimp [w]
    rw [← Real.rpow_mul_natCast hNpos.le]
    norm_num
  have hΔ' : Δ n q ≤ B * R * w :=
    (hΔ n q hreg).trans <| mul_le_mul
      (mul_le_mul_of_nonneg_left hq₂ hB) hquarter (by positivity) (by positivity)
  have hpath : (q : ℝ) * pathS n q ^ 2 = R := by unfold pathS R; ring
  have hle : Δ n q + C * q * pathS n q ^ 2 * w ≤ (B + C) * (R * w) := by
    rw [show C * (q : ℝ) * pathS n q ^ 2 * w = C * R * w by rw [mul_assoc C, hpath]]
    linarith
  have hsq := pow_le_pow_left₀
    (add_nonneg (hΔ₀ n q hreg) (show 0 ≤ C * (q : ℝ) * pathS n q ^ 2 * w by positivity)) hle 2
  have hv' : v n q ≤ A * R ^ 2 * w ^ 2 := by
    rw [hw₂]
    have hqR₂ : (q : ℝ) ^ 3 ≤ R ^ 2 := hqR.trans
      (by simpa [pow_two] using le_mul_of_one_le_right (by positivity : 0 ≤ R) hR)
    exact (hv n q hreg).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hqR₂ hA) (Real.rpow_nonneg hNpos.le _)
  calc
    p n q ≤ v n q + (Δ n q + C * q * pathS n q ^ 2 * w) ^ 2 := hp n q hreg
    _ ≤ A * R ^ 2 * w ^ 2 + ((B + C) * (R * w)) ^ 2 := add_le_add hv' hsq
    _ = _ := by
      simp only [mul_pow, hw₂, Real.rpow_neg hNpos.le, div_eq_mul_inv]
      dsimp [R]
      ring

/-- A uniform sixth-power success upper bound forces a uniform query lower bound at
any fixed positive success level. The positive coefficient is exactly `(s/C)^(1/6)`. -/
theorem query_lower_bound_of_path_success (p : ℕ → ℕ → ℝ) (regime : ℕ → ℕ → Prop)
    {C s : ℝ} (hC : 0 < C) (hs : 0 < s)
    (hp : ∀ n q, regime n q → p n q ≤
      C * ((n : ℝ) + 2) ^ 4 * (q : ℝ) ^ 6 / paperN n ^ (1 / 2 : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n q, regime n q → s ≤ p n q →
      c * paperN n ^ (1 / 12 : ℝ) / ((n : ℝ) + 2) ^ (2 / 3 : ℝ) ≤ (q : ℝ) := by
  refine ⟨(s / C) ^ (1 / 6 : ℝ), by positivity, ?_⟩
  intro n q hreg hsuccess
  have hN := paperN_pos n
  have hn : 0 < (n : ℝ) + 2 := by positivity
  have hpow {x a : ℝ} (hx : 0 ≤ x) : (x ^ a) ^ (6 : ℕ) = x ^ (6 * a) := by
    simpa [mul_comm] using (Real.rpow_mul_natCast hx a 6).symm
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (6 : ℕ) ≠ 0)).mp
  rw [div_pow, mul_pow, hpow (by positivity : 0 ≤ s / C), hpow hN.le, hpow hn.le]
  norm_num [Real.rpow_natCast]
  have hbase : s * paperN n ^ (1 / 2 : ℝ) ≤
      C * ((n : ℝ) + 2) ^ 4 * (q : ℝ) ^ 6 :=
    (le_div_iff₀ (Real.rpow_pos_of_pos hN _)).mp (hsuccess.trans (hp n q hreg))
  apply (div_le_iff₀ (pow_pos hn 4)).mpr
  calc
    s / C * paperN n ^ (1 / 2 : ℝ) =
        (s * paperN n ^ (1 / 2 : ℝ)) / C := by ring
    _ ≤ _ := (div_le_iff₀ hC).mpr (by convert hbase using 1; ring)

end Qatlib.Papers.WeldedTree26.MainResults
