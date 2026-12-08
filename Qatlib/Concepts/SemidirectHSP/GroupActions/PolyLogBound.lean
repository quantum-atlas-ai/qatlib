/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A logarithmic growth bound

Defines polylogarithmic domination on natural inputs and excludes it for the
identity function.
-/

@[expose] public section

namespace Qatlib.Concepts.SemidirectHSP.Polylogarithmic

set_option autoImplicit false

open Filter Asymptotics Real

/-- Eventual domination of the linear factor n/p by a fixed multiple of a logarithmic power. -/
def PolyLogBound (p : ℕ) (k : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ((n : ℝ) / p) ≤ c * (Real.log n) ^ k

/-- For a fixed positive denominator, linear growth eventually exceeds every fixed logarithmic power bound. -/
theorem not_polyLogBound (p k : ℕ) (c : ℝ) (hp : 0 < p) (hc : 0 < c) :
    ¬ PolyLogBound p k c := by
  intro hb
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hb
  have hle : ∀ c' : ℝ, 0 < c' → ∀ᶠ x in Filter.atTop, ‖Real.log x ^ k‖ ≤ c' * ‖(x : ℝ)‖ :=
    fun c' hc' => Asymptotics.isLittleO_iff.mp isLittleO_pow_log_id_atTop (c := c') hc'
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hle (1 / (4 * (p : ℝ) * c)) (by positivity))

  set n : ℕ := max N1 4 + Nat.ceil (max N2 0 : ℝ) + 1 with hndef
  have hn1 : N1 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have h4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hnceil : Nat.ceil (max N2 0 : ℝ) + 1 ≤ n := by omega
  have hnge : N2 ≤ (n : ℝ) := by
    have h1 : N2 ≤ (max N2 0 : ℝ) := le_max_left N2 (0 : ℝ)
    have h2 : (max N2 0 : ℝ) ≤ ((Nat.ceil (max N2 0 : ℝ) : ℕ) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (max N2 0 : ℝ) : ℕ) : ℝ)
        ≤ ((Nat.ceil (max N2 0 : ℝ) + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ _)
    have h4 : ((Nat.ceil (max N2 0 : ℝ) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnceil
    calc N2 ≤ (max N2 0 : ℝ) := h1
      _ ≤ ((Nat.ceil (max N2 0 : ℝ) : ℕ) : ℝ) := h2
      _ ≤ ((Nat.ceil (max N2 0 : ℝ) + 1 : ℕ) : ℝ) := h3
      _ ≤ (n : ℝ) := h4
  have hnpos : (0 : ℝ) ≤ (n : ℝ) := by linarith [hn4]
  have hlogpos : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith [h4r])
  have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have habsn : (n : ℝ) = ‖(n : ℝ)‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hnpos]

  have hkey : ((n : ℝ) / p) ≤ ((n : ℝ) / (4 * p)) := by
    have h2 := hN2 _ hnge
    rw [← habsn] at h2
    calc ((n : ℝ) / p) ≤ c * (Real.log (n : ℝ)) ^ k := hN1 n hn1
      _ = c * ‖Real.log (n : ℝ) ^ k‖ := by
          congr 1
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlogpos k)]
      _ ≤ c * ((1 / (4 * (p : ℝ) * c)) * (n : ℝ)) := mul_le_mul_of_nonneg_left h2 (le_of_lt hc)
      _ = ((n : ℝ) / (4 * p)) := by
          field_simp [hpr, show (0 : ℝ) < c from hc]
  have hle : (n : ℝ) ≤ (n : ℝ) / 4 := by
    have h5 := mul_le_mul_of_nonneg_right hkey hpr.le
    field_simp at h5
    linarith [h4r]
  exact absurd hle (by linarith [h4r, hnpos])

end Qatlib.Concepts.SemidirectHSP.Polylogarithmic
