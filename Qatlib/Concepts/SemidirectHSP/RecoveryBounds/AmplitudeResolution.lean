/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic

/-!
# Amplitude resolution and dyadic obstructions

Uses isometry normalization and dyadic arithmetic to analyze the resolution
required by an explicit amplitude encoding.
-/

@[expose] public section

namespace Qatlib.Concepts.SemidirectHSP.AmplitudeResolution

open Finset
open scoped BigOperators


/-- Amp square. -/
theorem amp_sq {η : ℝ} (hη : 0 < η) : (1 / Real.sqrt η) ^ 2 = 1 / η := by
  rw [div_pow, one_pow, Real.sq_sqrt hη.le]

/-- Col norm one. -/
theorem col_norm_one {η : ℝ} (hη : 0 < η) : η * (1 / Real.sqrt η) ^ 2 = 1 := by
  rw [amp_sq hη, mul_one_div, div_self hη.ne']

/-- Isometry norm square. -/
theorem isometry_norm_sq (K : ℕ) (η : Fin K → ℝ) (hη : ∀ c, 0 < η c) :
    ∑ c, η c * (1 / Real.sqrt (η c)) ^ 2 = (K : ℝ) := by
  have h : ∀ c, η c * (1 / Real.sqrt (η c)) ^ 2 = 1 := fun c => col_norm_one (hη c)
  calc ∑ c, η c * (1 / Real.sqrt (η c)) ^ 2 = ∑ _c : Fin K, (1 : ℝ) :=
        Finset.sum_congr rfl (fun c _ => h c)
    _ = (K : ℝ) := by simp

/-- Elem mono. -/
theorem elem_mono {ηmin ηc : ℝ} (h : 0 < ηmin) (hle : ηmin ≤ ηc) :
    1 / ηc ≤ 1 / ηmin :=
  one_div_le_one_div_of_le h hle

/-- Flat state uniform. -/
theorem flat_state_uniform {μ : ℝ} {K : ℕ} {dim : ℝ} (_hμ : 0 < μ)
    (h : (K : ℝ) * μ = dim) :
    1 / Real.sqrt (μ * K) = 1 / Real.sqrt dim := by
  rw [mul_comm μ (K : ℝ), h]

/-- Parseval flat. -/
theorem parseval_flat {K : ℕ} (η : Fin K → ℝ) (hη : ∀ c, 0 ≤ η c) (dim : ℝ)
    (hsum : ∑ c, η c = dim) :
    ∑ c, (Real.sqrt (η c)) ^ 2 = dim := by
  simpa [Real.sq_sqrt (hη _)] using hsum

/-- Not dyadic. -/
theorem not_dyadic {p X : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hX : p ∣ X) (a j : ℕ) :
    a * X ≠ 2 ^ j := by
  intro h
  have hdvd : p ∣ a * X := dvd_mul_of_dvd_right hX a
  rw [h] at hdvd
  have hp2dvd : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
  have h3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have := Nat.le_of_dvd (by norm_num : 0 < 2) hp2dvd
  omega

/-- Prob not dyadic. -/
theorem prob_not_dyadic {p X : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hX : p ∣ X) (hX0 : 0 < X)
    (a : ℤ) (j : ℕ) :
    (a : ℚ) / 2 ^ j ≠ 1 / ((X : ℕ) : ℚ) := by
  intro h
  have hXq : ((X : ℕ) : ℚ) ≠ 0 := by
    have : (0 : ℚ) < ((X : ℕ) : ℚ) := by exact_mod_cast hX0
    exact ne_of_gt this
  have h2j : (2 : ℚ) ^ j ≠ 0 := by positivity

  have hmain : (a : ℚ) * ((X : ℕ) : ℚ) = (2 : ℚ) ^ j := by
    rw [div_eq_div_iff h2j hXq] at h
    simpa using h

  have hZ : a * ((X : ℕ) : ℤ) = (2 : ℤ) ^ j := by
    have hc : ((a * ((X : ℕ) : ℤ) : ℤ) : ℚ) = (((2 : ℤ) ^ j : ℤ) : ℚ) := by
      push_cast
      exact hmain
    exact_mod_cast hc

  have hnat : a.natAbs * X = 2 ^ j := by
    have h1 := congrArg Int.natAbs hZ
    rw [Int.natAbs_mul, Int.natAbs_pow] at h1
    simpa using h1
  exact not_dyadic hp hp2 hX a.natAbs j hnat

/-- Resolution. -/
theorem resolution {X ε D : ℝ} (hX : 0 < X) (hε : 0 < ε) (hD : 0 < D)
    (h : 1 / (D * X) ≤ 2 * ε / Real.sqrt X + ε ^ 2) :
    1 / (X * (2 * ε / Real.sqrt X + ε ^ 2)) ≤ D := by
  have hA : (0 : ℝ) < 2 * ε / Real.sqrt X + ε ^ 2 := by positivity
  have h' : 1 ≤ (2 * ε / Real.sqrt X + ε ^ 2) * (D * X) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < D * X)] at h
    simpa using h
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < X * (2 * ε / Real.sqrt X + ε ^ 2))]
  calc (1 : ℝ) ≤ (2 * ε / Real.sqrt X + ε ^ 2) * (D * X) := h'
    _ = D * (X * (2 * ε / Real.sqrt X + ε ^ 2)) := by ring

/-- Resolution at dim. -/
theorem resolution_at_dim {m N : ℕ} {ε D : ℝ} (hm : 0 < m) (_hN : 0 < N) (hε : 0 < ε)
    (hD : 0 < D)
    (h : 1 / (D * ((m : ℝ) ^ N)) ≤ 2 * ε / Real.sqrt ((m : ℝ) ^ N) + ε ^ 2) :
    1 / ((m : ℝ) ^ N * (2 * ε / Real.sqrt ((m : ℝ) ^ N) + ε ^ 2)) ≤ D := by
  have hX : 0 < (m : ℝ) ^ N := by
    have : 0 < (m : ℝ) := by exact_mod_cast hm
    positivity
  exact resolution hX hε hD h

/-- Binom total. -/
theorem binom_total (N : ℕ) : ∑ j ∈ Finset.range (N + 1), N.choose j = 2 ^ N :=
  Nat.sum_range_choose N

/-- Fiber partition. -/
theorem fiber_partition (N q : ℕ) (hq : 0 < q) :
    ∑ c ∈ Finset.range q, ((Finset.range (N + 1)).filter (fun j => j % q = c)).card = N + 1 := by
  have H : ∀ j ∈ Finset.range (N + 1), j % q ∈ Finset.range q :=
    fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hq)
  have := Finset.card_eq_sum_card_fiberwise (s := Finset.range (N + 1)) (t := Finset.range q)
    (f := fun j => j % q) H
  simpa using this.symm

end Qatlib.Concepts.SemidirectHSP.AmplitudeResolution
