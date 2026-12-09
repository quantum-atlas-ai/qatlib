/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Discrete Gaussian normalization on the clock register

The grid-centered Gaussian of [DiscreteClock22], Eqs. (47)–(50) is defined
using the shorter of the two cyclic distances. A portion of the clock
within one width of the center supplies a uniform lower bound on the
normalization mass.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {N : ℕ} [NeZero N]

/-- The unnormalized Gaussian amplitude at clock index `j` with center `c`. -/
noncomputable def gaussAmp (δ σ : ℝ) (c j : ZMod N) : ℝ :=
  Real.exp (-((δ * ((min (j - c).val (N - (j - c).val) : ℕ) : ℝ) / σ) ^ 2))

/-- The sum of squared Gaussian amplitudes, whose inverse square root is the
normalization factor in [DiscreteClock22], Eq. (47). -/
noncomputable def gaussMass (δ σ : ℝ) (c : ZMod N) : ℝ :=
  ∑ j, gaussAmp δ σ c j ^ 2

/-- The normalization mass is invariant under translating the grid center. -/
theorem gauss_shift (δ σ : ℝ) (c : ZMod N) : gaussMass δ σ c = gaussMass δ σ (0 : ZMod N) := by
  unfold gaussMass
  refine Fintype.sum_equiv (Equiv.subRight c) _ _ fun j => ?_
  simp [gaussAmp]

/-- Each of the first `J` grid points after the center contributes at least
`exp(-2)` to the squared norm when `J*δ ≤ σ`. This is the finite mass lower
bound used to bound normalization in [DiscreteClock22], Lemma 5. -/
theorem gauss_mass (δ σ : ℝ) (c : ZMod N) (J : ℕ) (hJ : J ≤ N)
    (hδ : 0 ≤ δ) (hσ : 0 < σ) (hwidth : (J : ℝ) * δ ≤ σ) :
    (J : ℝ) * Real.exp (-2) ≤ gaussMass δ σ c := by
  rw [gauss_shift]
  let s : Finset (ZMod N) := (Finset.range J).image fun n : ℕ => (n : ZMod N)
  have hcard : s.card = J := by
    have hinj : Set.InjOn (fun n : ℕ => (n : ZMod N)) ↑(Finset.range J) := by
      intro i hi j hj he
      have hil : i < N := (Finset.mem_range.mp hi).trans_le hJ
      have hjl : j < N := (Finset.mem_range.mp hj).trans_le hJ
      simpa only [ZMod.val_natCast_of_lt hil, ZMod.val_natCast_of_lt hjl] using congrArg (fun x : ZMod N => x.val) he
    dsimp [s]
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  calc
    (J : ℝ) * Real.exp (-2) = ∑ _j ∈ s, Real.exp (-2) := by simp [hcard]
    _ ≤ ∑ j ∈ s, gaussAmp δ σ (0 : ZMod N) j ^ 2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
      have hnJ := Finset.mem_range.mp hn
      have hlt : n < N := hnJ.trans_le hJ
      let d : ℝ := ((min n (N - n) : ℕ) : ℝ)
      have hd₀ : 0 ≤ d := Nat.cast_nonneg _
      have hdJ : d ≤ (J : ℝ) := by
        dsimp [d]
        exact_mod_cast (min_le_left n (N - n)).trans hnJ.le
      have hx₀ : 0 ≤ δ * d / σ := div_nonneg (mul_nonneg hδ hd₀) hσ.le
      have hx₁ : δ * d / σ ≤ 1 := by
        apply (div_le_one hσ).mpr
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hdJ hδ).trans hwidth
      have hsq := (sq_le_sq₀ hx₀ (by norm_num : (0 : ℝ) ≤ 1)).mpr hx₁
      simp only [gaussAmp, sub_zero, ZMod.val_natCast_of_lt hlt]
      change Real.exp (-2) ≤ Real.exp (-((δ * d / σ) ^ 2)) ^ 2
      rw [pow_two, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ gaussMass δ σ (0 : ZMod N) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun _ _ _ => sq_nonneg _)

/-- The normalization in [DiscreteClock22], Lemma 5, Eq. (50) is at most
`√(2e²) √(δ/σ)` when the grid resolves the Gaussian by at least two
steps per width and the width is at most one period. -/
theorem gauss_norm (c : ZMod N) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hlo : 2 ≤ σ / δ) (hhi : σ / δ ≤ (N : ℝ)) :
    Real.sqrt ((gaussMass δ σ c)⁻¹) ≤ Real.sqrt (2 * Real.exp 2) * Real.sqrt (δ / σ) := by
  let J := ⌊σ / δ⌋₊
  have hJN : J ≤ N := Nat.floor_le_of_le hhi
  have hwidth : (J : ℝ) * δ ≤ σ :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hσ.le hδ.le))
  have hhalf : (σ / δ) / 2 ≤ (J : ℝ) := by
    have hrem : σ / δ < (J : ℝ) + 1 := Nat.lt_floor_add_one (σ / δ)
    linarith
  have he : 0 < Real.exp (-2) := Real.exp_pos _
  have scale_pos : 0 < (σ / δ) / 2 * Real.exp (-2) := by positivity
  have hm : (σ / δ) / 2 * Real.exp (-2) ≤ gaussMass δ σ c :=
    (mul_le_mul_of_nonneg_right hhalf he.le).trans (gauss_mass δ σ c J hJN hδ.le hσ hwidth)
  have hrec : (gaussMass δ σ c)⁻¹ ≤ ((σ / δ) / 2 * Real.exp (-2))⁻¹ :=
    (inv_le_inv₀ (lt_of_lt_of_le scale_pos hm) scale_pos).mpr hm
  have hexpress : ((σ / δ) / 2 * Real.exp (-2))⁻¹ = (2 * Real.exp 2) * (δ / σ) := by
    rw [Real.exp_neg, mul_inv, inv_inv]
    field_simp
  rw [hexpress] at hrec
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.exp 2)]
  exact Real.sqrt_le_sqrt hrec

end Qatlib.Papers.DiscreteClock22.MainResults
