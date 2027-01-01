/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Corrections
public import Qatlib.Foundations.Search.Walks.WalkReduction.SearchDynamics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact compressed energies and a uniform bound on their separation

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Basis

open Matrix BasisExact CubicSpectrum
variable {n γ lam : ℝ}

open SearchDynamics

/-- Mean of the two compression energies. -/
def mid (n : ℝ) (v : Fin 3 → ℝ) :=
  (compressed n v 0 0 + compressed n v 1 1)/2

/-- Half the mismatch of the two diagonal entries. -/
def bias (n : ℝ) (v : Fin 3 → ℝ) :=
  (compressed n v 0 0 - compressed n v 1 1)/2

/-- Half of the actual gap in the two-dimensional compression. -/
def radius (n : ℝ) (v : Fin 3 → ℝ) :=
  frequency (bias n v) (compressed n v 0 1)

/-- The characteristic equation factors at the true mean, including its shift. -/
theorem factorization {v : Fin 3 → ℝ} (hm : mode n lam v) (x : ℝ) :
    (compressed n v - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (x - (mid n v + radius n v)) * (x - (mid n v - radius n v)) := by
  have he : compressed n v - x • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      hamiltonian (bias n v) (compressed n v 0 1) - (x-mid n v) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hamiltonian,bias,mid,compression hm] <;> ring
  rw [he,det_sub_scalar,radius]
  ring

/-- Both energies of this two-dimensional matrix, exactly. -/
theorem roots {v : Fin 3 → ℝ} (hm : mode n lam v) (x : ℝ) :
    (compressed n v - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
    x = mid n v + radius n v ∨ x = mid n v - radius n v := by
  rw [factorization hm,mul_eq_zero,sub_eq_zero,sub_eq_zero]

/-- Both the remaining shift error and the bias are of second order. -/
theorem centering (hn : 216 ≤ n) {v : Fin 3 → ℝ} (hm : mode n lam v) :
    |mid n v - center n| ≤ 76/n^2 ∧ |bias n v| ≤ 76/n^2 := by
  obtain ⟨a,b,_,_⟩ := entries_bound hn hm
  rw [abs_le] at a b
  rw [mid,bias,abs_le,abs_le]
  simp only [div_eq_mul_inv] at a b ⊢
  constructor <;> constructor <;> linarith only [a,b]

/-- The transition term cannot be canceled by its much smaller correction. -/
theorem coupling_negative (hn : 216 ≤ n) {v : Fin 3 → ℝ} (hm : mode n lam v) :
    compressed n v 0 1 ≤ -(1/(n*Real.sqrt n)) := by
  have hp : 0 < n := by linarith
  have hs : 0 < Real.sqrt n := by positivity
  have hb : (2:ℝ) ≤ Real.sqrt 6 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),Real.sqrt_nonneg 6]
  have h₁ : 45/(n^2*Real.sqrt n) ≤ 1/(n*Real.sqrt n) := by field_simp; linarith
  have h₂ : 2/(n*Real.sqrt n) ≤ splitting n :=
    div_le_div_of_nonneg_right hb (by positivity)
  have h₃ := (abs_le.mp (entries_bound hn hm).2.2.1).2
  rw [show 2/(n*Real.sqrt n) = 2*(1/(n*Real.sqrt n)) by ring] at h₂
  linarith

/-- Difference between the exact half-gap and the magnitude of the transition.
Using the square of the bias gains a power over the raw diagonal bound. -/
theorem radius_error (hn : 216 ≤ n) {v : Fin 3 → ℝ} (hm : mode n lam v) :
    0 ≤ radius n v + compressed n v 0 1 ∧
    radius n v + compressed n v 0 1 ≤ 2888/(n^2*Real.sqrt n) := by
  have hp : 0 < n := by linarith
  have hs : 0 < Real.sqrt n := by positivity
  have h := coupling_negative hn hm
  have hr : 0 ≤ radius n v := Real.sqrt_nonneg _
  have he : (radius n v)^2 = (bias n v)^2 + (compressed n v 0 1)^2 :=
    frequency_sq _ _
  have hg : 0 ≤ radius n v + compressed n v 0 1 := by
    have ht : -compressed n v 0 1 ≤ radius n v :=
      le_of_sq_le_sq (by rw [neg_sq,he]; nlinarith [sq_nonneg (bias n v)]) hr
    linarith
  refine ⟨hg,?_⟩
  have hc := pow_le_pow_left₀ (abs_nonneg _) (centering hn hm).2 2
  rw [sq_abs] at hc
  have ht : 2/(n*Real.sqrt n) ≤ radius n v - compressed n v 0 1 := by
    rw [show 2/(n*Real.sqrt n) = 2*(1/(n*Real.sqrt n)) by ring]
    linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2/(n*Real.sqrt n))
  refine (mul_le_mul_of_nonneg_left ht hg).trans ?_
  have hu : 2888/(n^2*Real.sqrt n) * (2/(n*Real.sqrt n)) = (76/n^2)^2 := by
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring
  rw [hu]
  nlinarith only [he,hc]

/-- The actual half-gap differs from the printed leading term by at most
a fixed multiple of n raised to the negative five-halves power. -/
theorem radius_bound (hn : 216 ≤ n) {v : Fin 3 → ℝ} (hm : mode n lam v) :
    |radius n v - splitting n| ≤ 2933/(n^2*Real.sqrt n) := by
  have hp : 0 < n := by linarith
  obtain ⟨a,b⟩ := radius_error hn hm
  have h := abs_le.mp (entries_bound hn hm).2.2.1
  rw [abs_le]
  have hc : 0 ≤ 1/(n^2*Real.sqrt n) := by positivity
  simp only [div_eq_mul_inv] at b h hc ⊢
  constructor <;> linarith only [a,b,h,hc]

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
