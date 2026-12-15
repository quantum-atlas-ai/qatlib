/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Dyadic precision for Clifford–T words

A polylogarithmic approximation bound with exponent at most four gives a natural quartic
word bound at precision `2⁻ᵏ`. A fixed precision offset enters the range of the input
estimate even for coarse requests.
-/

@[expose] public section

namespace Qatlib.Foundations.GateSynthesis.LocalQFTSynth

open scoped Matrix.Norms.L2Operator

/-- Operator-norm tolerance for a request with `k` bits of precision. -/
noncomputable def dyadicTolerance (k : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ k

/-- A polylogarithmic word approximation theorem with exponent at most four yields a
single natural quartic length bound for all targets and all positive dyadic precisions. -/
theorem exists_word_dyadic_of_polylog {L : Type} (eval : List L → Matrix (Fin 2) (Fin 2) ℂ)
    (S : Set (Matrix (Fin 2) (Fin 2) ℂ)) {p : ℝ} (hp : 0 ≤ p) (hp4 : p ≤ 4)
    (hApprox : ∃ K e : ℝ, 0 < K ∧ 0 < e ∧ ∀ ε : ℝ, 0 < ε → ε ≤ e →
      ∀ U ∈ S, ∃ u : List L, ‖U - eval u‖ ≤ ε ∧
        (u.length : ℝ) ≤ K * (Real.log ε⁻¹) ^ p) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (U : Matrix (Fin 2) (Fin 2) ℂ), U ∈ S →
      ∀ k : ℕ, 1 ≤ k → ∃ u : List L,
        ‖eval u - U‖ ≤ dyadicTolerance k ∧ u.length ≤ C * k ^ 4 := by
  obtain ⟨K, e, hK, he, hSK⟩ := hApprox
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one he (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hanti : Antitone dyadicTolerance := by
    intro a b hab
    simpa only [dyadicTolerance, inv_pow] using
      inv_pow_anti (by norm_num : (1 : ℝ) ≤ 2) hab
  let B : ℝ := K * ((s : ℝ) + 1) ^ (4 : ℕ)
  refine ⟨⌈B⌉₊ + 1, by omega, ?_⟩
  intro U hU k hk
  let ε := dyadicTolerance (k + s)
  have hε : 0 < ε := by dsimp [ε, dyadicTolerance]; positivity
  have hmono : ε ≤ dyadicTolerance s := hanti (by omega)
  obtain ⟨u, hu, hlen⟩ := hSK ε hε (hmono.trans hs.le) U hU
  refine ⟨u, ?_, ?_⟩
  · rw [norm_sub_rev]
    exact hu.trans (hanti (by omega))
  have hlog : Real.log ε⁻¹ = ((k : ℝ) + s) * Real.log 2 := by
    have hInv : ε⁻¹ = (2 : ℝ) ^ (k + s) := by simp [ε, dyadicTolerance, inv_pow]
    rw [hInv, Real.log_pow, Nat.cast_add]
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hs' : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
  have hks : (k : ℝ) + s ≤ ((s : ℝ) + 1) * k := by
    nlinarith [mul_nonneg hs' (sub_nonneg.mpr hk')]
  have hbase : 1 ≤ ((s : ℝ) + 1) * k := by linarith
  have hlogle : Real.log ε⁻¹ ≤ ((s : ℝ) + 1) * k := by
    rw [hlog]
    have ht : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_of_le_one_right (by positivity) ht).trans hks
  have hpow : (Real.log ε⁻¹) ^ p ≤ (((s : ℝ) + 1) * k) ^ (4 : ℕ) := by
    calc
      _ ≤ (((s : ℝ) + 1) * k) ^ p :=
        Real.rpow_le_rpow (by rw [hlog]; positivity) hlogle hp
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hbase (by simpa using hp4)
  exact_mod_cast (calc
    (u.length : ℝ) ≤ K * (Real.log ε⁻¹) ^ p := hlen
    _ ≤ K * (((s : ℝ) + 1) * k) ^ (4 : ℕ) :=
      mul_le_mul_of_nonneg_left hpow hK.le
    _ = B * (k : ℝ) ^ (4 : ℕ) := by rw [mul_pow, mul_assoc]
    _ ≤ ((⌈B⌉₊ : ℝ) + 1) * (k : ℝ) ^ (4 : ℕ) :=
      mul_le_mul_of_nonneg_right ((Nat.le_ceil B).trans (by linarith)) (by positivity))

end Qatlib.Foundations.GateSynthesis.LocalQFTSynth
