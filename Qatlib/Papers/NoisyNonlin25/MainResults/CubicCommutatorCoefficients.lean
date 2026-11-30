/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coefficients in the cubic commutator

Proposition 3 of [Bravyi, Manson-Sawko, Zayats and Zhuk, arXiv:2507.06198v2]
(https://arxiv.org/html/2507.06198v2) bounds the cubic coefficients of the
commutator with the dissipative generator. The weighted cyclic cancellation
from the divergence-free condition controls the frequency mismatch.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.NoisyNonlin25.MainResults

/-- Equation (112). The weighted cyclic identity absorbs the potentially
large rate multiplying the distinguished coefficient. -/
theorem cyclic_frequency_mismatch_le {li lj lk ci cj ck J : ℝ}
    (hj : 0 ≤ lj) (hk : 0 ≤ lk)
    (hci : |ci| ≤ J) (hcj : |cj| ≤ J) (hck : |ck| ≤ J)
    (hcycle : li * ci + lj * cj + lk * ck = 0) :
    |ci| * |lj + lk - li| ≤ 2 * J * (lj + lk) := by
  have hrewrite : ci * (lj + lk - li) = ci * (lj + lk) + cj * lj + ck * lk := by
    linarith only [hcycle]
  calc
    _ = |ci * (lj + lk - li)| := (abs_mul _ _).symm
    _ = |ci * (lj + lk) + cj * lj + ck * lk| := congrArg abs hrewrite
    _ ≤ |ci * (lj + lk) + cj * lj| + |ck * lk| := abs_add_le _ _
    _ ≤ (|ci * (lj + lk)| + |cj * lj|) + |ck * lk| :=
      add_le_add_left (abs_add_le _ _) _
    _ = (|ci| * (lj + lk) + |cj| * lj) + |ck| * lk := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (add_nonneg hj hk),
        abs_of_nonneg hj, abs_of_nonneg hk]
    _ ≤ (J * (lj + lk) + J * lj) + J * lk := by
      gcongr
    _ = _ := by ring

private theorem sqrt_frequency_weight {li lj lk : ℝ} (hi : 0 < li) (hj : 0 < lj)
    (hk : 0 < lk) :
    Real.sqrt li * (Real.sqrt (lj * lk))⁻¹ = Real.sqrt (li * lj * lk) / (lj * lk) := by
  have hp : 0 < lj * lk := mul_pos hj hk
  have hs : 0 < Real.sqrt (lj * lk) := Real.sqrt_pos.2 hp
  have hsq := Real.mul_self_sqrt hp.le
  rw [mul_assoc, Real.sqrt_mul hi.le]
  apply (eq_div_iff hp.ne').2
  calc
    Real.sqrt li * (Real.sqrt (lj * lk))⁻¹ * (lj * lk) =
        Real.sqrt li * (Real.sqrt (lj * lk))⁻¹ *
          (Real.sqrt (lj * lk) * Real.sqrt (lj * lk)) :=
      congrArg (fun t => Real.sqrt li * (Real.sqrt (lj * lk))⁻¹ * t) hsq.symm
    _ = Real.sqrt li * ((Real.sqrt (lj * lk))⁻¹ * Real.sqrt (lj * lk)) *
        Real.sqrt (lj * lk) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hs.ne', mul_one]

private theorem reciprocal_sum_le {m lj lk : ℝ} (hm : 0 < m)
    (hj : m ≤ lj) (hk : m ≤ lk) :
    (lj + lk) / (lj * lk) ≤ 2 * m⁻¹ := by
  have hj' := hm.trans_le hj
  have hk' := hm.trans_le hk
  have heq : (lj + lk) / (lj * lk) = lj⁻¹ + lk⁻¹ := by
    field_simp
    ring
  have h1 : lj⁻¹ ≤ m⁻¹ := by
    simpa only [one_div] using (one_div_le_one_div_of_le hm hj)
  have h2 : lk⁻¹ ≤ m⁻¹ := by
    simpa only [one_div] using (one_div_le_one_div_of_le hm hk)
  rw [heq]
  linarith only [h1, h2]

/-- Proposition 3, Eq. (111). The first rate is indexed by zero in Lean.
The three cyclically ordered entries of the same coefficient tensor satisfy
the weighted divergence-free identity. -/
theorem proposition3_cubic_commutator_bound {n : ℕ} (lam : Fin (n + 1) → ℝ)
    (c : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ)
    {J : ℝ} (hJ : 0 ≤ J) (hlam0 : 0 < lam 0) (hlam : ∀ j, lam 0 ≤ lam j)
    (hcoeff : ∀ i j k, |c i j k| ≤ J)
    (i j k : Fin (n + 1))
    (hcycle : lam i * c i j k + lam j * c j k i + lam k * c k i j = 0) :
    |c i j k| * Real.sqrt (lam i) * (Real.sqrt (lam j * lam k))⁻¹ *
      |lam j + lam k - lam i| ≤ 4 * J * (lam 0)⁻¹ * Real.sqrt (lam i * lam j * lam k) := by
  have hi := hlam0.trans_le (hlam i)
  have hj := hlam0.trans_le (hlam j)
  have hk := hlam0.trans_le (hlam k)
  have hmismatch := cyclic_frequency_mismatch_le hj.le hk.le
    (hcoeff i j k) (hcoeff j k i) (hcoeff k i j) hcycle
  have hweight := sqrt_frequency_weight hi hj hk
  have hscale : 0 ≤ Real.sqrt (lam i * lam j * lam k) / (lam j * lam k) := by positivity
  calc
    _ = (|c i j k| * |lam j + lam k - lam i|) *
        (Real.sqrt (lam i) * (Real.sqrt (lam j * lam k))⁻¹) := by ring
    _ = (|c i j k| * |lam j + lam k - lam i|) *
        (Real.sqrt (lam i * lam j * lam k) / (lam j * lam k)) := by rw [hweight]
    _ ≤ (2 * J * (lam j + lam k)) *
        (Real.sqrt (lam i * lam j * lam k) / (lam j * lam k)) :=
      mul_le_mul_of_nonneg_right hmismatch hscale
    _ = (2 * J * ((lam j + lam k) / (lam j * lam k))) *
        Real.sqrt (lam i * lam j * lam k) := by ring
    _ ≤ (2 * J * (2 * (lam 0)⁻¹)) * Real.sqrt (lam i * lam j * lam k) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (reciprocal_sum_le hlam0 (hlam j) (hlam k)) (by positivity))
        (Real.sqrt_nonneg _)
    _ = _ := by ring

end Qatlib.Papers.NoisyNonlin25.MainResults
