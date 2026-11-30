/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral mixing for the relation search

For the spectral step in [ChildsJaoSoukharev2014], Theorem 2.1 and Corollary 2.2
([arXiv](https://arxiv.org/abs/1012.4019v3)), a finite doubly stochastic transition matrix
is compared with the uniform averaging projection in the Euclidean operator norm.
An inverse power of the log discriminant in this norm gives the logarithmic walk
length and the half-uniform lower bound on the mass of every target set.
The same estimates apply after deletion when the changed spectral bound fits the
given rate. Proposition 4.3 uses the mass bound with a smooth target set.

The arithmetic estimates for the ideal-class walk and the smooth set enter as
hypotheses. For nonnegative matrices, the entries of the matrix powers are
the endpoint probabilities.
-/

@[expose] public section

open Matrix Real
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Papers.EllipticIsog10.MainResults

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The matrix that sends a vector to its average in every coordinate. -/
noncomputable def uniformProjection (V : Type*) [Fintype V] : Matrix V V ℝ :=
  fun _ _ => (Fintype.card V : ℝ)⁻¹

/-- Every entry is bounded in absolute value by the Euclidean operator norm. -/
theorem abs_entry_le_operator_norm (A : Matrix V V ℝ) (i j : V) : |A i j| ≤ ‖A‖ := by
  let x : EuclideanSpace ℝ V := EuclideanSpace.single j 1
  have hx : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  calc
    |A i j| = ‖((EuclideanSpace.equiv V ℝ).symm (A *ᵥ x)) i‖ := by
      change |A i j| = ‖(A *ᵥ Pi.single j 1) i‖
      rw [Matrix.mulVec_single_one, Real.norm_eq_abs]
      rfl
    _ ≤ ‖(EuclideanSpace.equiv V ℝ).symm (A *ᵥ x)‖ :=
      PiLp.norm_apply_le _ i
    _ ≤ ‖A‖ := by simpa [hx] using A.l2_opNorm_mulVec x

/-- Once the centered operator norm to the walk length is at most half a
uniform point mass, every target set receives at least half its uniform mass. -/
theorem subset_mass_ge_half_uniform
    (P : Matrix V V ℝ) (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1)
    {t : ℕ} (ht : 0 < t)
    (hcontract : ‖P - uniformProjection V‖ ^ t ≤ (Fintype.card V : ℝ)⁻¹ / 2)
    (i : V) (S : Finset V) :
    (S.card : ℝ) / (2 * Fintype.card V) ≤ ∑ j ∈ S, (P ^ t) i j := by
  let J := uniformProjection V
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have hpj : P * J = J := by
    ext a b
    simp [J, uniformProjection, Matrix.mul_apply, ← Finset.sum_mul, hrow]
  have hjp : J * P = J := by
    ext a b
    simp [J, uniformProjection, Matrix.mul_apply, ← Finset.mul_sum, hcol]
  have hjj : J * J = J := by
    ext a b
    simp [J, uniformProjection, Matrix.mul_apply, nsmul_eq_mul, hn]
  have hpower (k : ℕ) : P ^ (k + 1) = (P - J) ^ (k + 1) + J := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ P (k + 1), ih, add_mul, hjp, pow_succ (P - J) (k + 1)]
      have hkill : (P - J) ^ (k + 1) * J = 0 := by
        rw [pow_succ, mul_assoc, sub_mul, hpj, hjj, sub_self, mul_zero]
      rw [mul_sub, hkill, sub_zero]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have hcenter : P ^ (k + 1) - J = (P - J) ^ (k + 1) := by rw [hpower, add_sub_cancel_right]
  calc
    (S.card : ℝ) / (2 * Fintype.card V) = ∑ _j ∈ S, (Fintype.card V : ℝ)⁻¹ / 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp
    _ ≤ ∑ j ∈ S, (P ^ (k + 1)) i j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hpow : ‖P ^ (k + 1) - J‖ ≤ ‖P - J‖ ^ (k + 1) := by
        rw [hcenter]
        exact norm_pow_le' _ ht
      have h := (abs_entry_le_operator_norm (P ^ (k + 1) - J) i j).trans
        (hpow.trans hcontract)
      change |(P ^ (k + 1)) i j - (Fintype.card V : ℝ)⁻¹| ≤ _ at h
      linarith [(abs_le.mp h).1]

/-- A log-discriminant spectral rate with exponent β suffices for mixing in
C log |V| / log log D steps, with one constant C > 1 for all matrices and sizes. -/
theorem uniform_logarithmic_mixing (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ, 1 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V], 2 ≤ Fintype.card V →
        ∀ (P : Matrix V V ℝ), (∀ i, ∑ j, P i j = 1) → (∀ j, ∑ i, P i j = 1) →
          ∀ {D : ℝ}, 1 < log D →
            ‖P - uniformProjection V‖ ≤ exp (-β * log (log D)) →
            ∀ {t : ℕ}, C * log (Fintype.card V) / log (log D) ≤ t →
              ∀ (i : V) (S : Finset V),
                (S.card : ℝ) / (2 * Fintype.card V) ≤ ∑ j ∈ S, (P ^ t) i j := by
  refine ⟨max 2 (2 / β), lt_of_lt_of_le (by norm_num) (le_max_left ..), ?_⟩
  intro V _ _ hsize P hrow hcol D hD hnorm t ht i S
  let n : ℝ := Fintype.card V
  have hn : (2 : ℝ) ≤ n := by
    change (2 : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast hsize
  have hn0 : 0 < n := by linarith
  have hlogn : 0 < log n := log_pos (by linarith)
  have hlogD : 0 < log (log D) := log_pos hD
  have ht' := (div_le_iff₀ hlogD).mp ht
  have hbase : (2 / β) * log n ≤ (t : ℝ) * log (log D) :=
    (mul_le_mul_of_nonneg_right (le_max_right 2 (2 / β)) hlogn.le).trans ht'
  have hscaled := mul_le_mul_of_nonneg_left hbase hβ.le
  have heq : β * (2 / β * log n) = 2 * log n := by
    field_simp
  rw [heq] at hscaled
  have htpos : 0 < t := by
    by_contra ht0
    have hz : t = 0 := Nat.eq_zero_of_not_pos ht0
    simp [hz] at hscaled
    linarith
  apply subset_mass_ge_half_uniform P hrow hcol htpos _ i S
  calc
    ‖P - uniformProjection V‖ ^ t ≤ exp (-β * log (log D)) ^ t :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ = exp ((-β * log (log D)) * (t : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
    _ ≤ exp (-(log 2 + log n)) := by
      apply exp_le_exp.mpr
      have hlog := log_le_log (by norm_num : (0 : ℝ) < 2) hn
      linarith only [hscaled, hlog,
        show (-β * log (log D)) * (t : ℝ) = -(β * ((t : ℝ) * log (log D))) by ring]
    _ = n⁻¹ / 2 := by
      rw [exp_neg, exp_add, exp_log (by norm_num : (0 : ℝ) < 2), exp_log hn0]
      field_simp

/-- If the full transition is a mixture of retained and deleted transitions,
the retained centered norm is at most the full norm budget plus the deleted
weight times its centered norm budget, divided by the retained weight. -/
theorem retained_operator_norm_le
    (P R D : Matrix V V ℝ) {ε a b : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1)
    (hmix : P = (1 - ε) • R + ε • D)
    (hP : ‖P - uniformProjection V‖ ≤ a) (hD : ‖D - uniformProjection V‖ ≤ b) :
    ‖R - uniformProjection V‖ ≤ (a + ε * b) / (1 - ε) := by
  let J := uniformProjection V
  have hsplit : (1 - ε) • (R - J) = (P - J) - ε • (D - J) := by
    rw [hmix]
    ext i j
    simp
    ring
  refine (le_div_iff₀ (sub_pos.mpr hε')).mpr ?_
  calc
    ‖R - J‖ * (1 - ε) = ‖(1 - ε) • (R - J)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hε'.le), mul_comm]
    _ ≤ ‖P - J‖ + ‖ε • (D - J)‖ := by rw [hsplit]; exact norm_sub_le _ _
    _ ≤ a + ε * b := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
      exact add_le_add hP (mul_le_mul_of_nonneg_left hD hε)

/-- Under the smooth-class count and class-number estimates used in
Proposition 4.3, a mixed walk hits the smooth set with mass at least
the supplied smoothness factor divided by twice the log discriminant. -/
theorem smooth_trial_mass_lower
    (P : Matrix V V ℝ) (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1)
    {t : ℕ} (ht : 0 < t)
    (hcontract : ‖P - uniformProjection V‖ ^ t ≤ (Fintype.card V : ℝ)⁻¹ / 2)
    (i : V) (smooth : Finset V) {D p : ℝ} (hD : 1 < D) (hp : 0 ≤ p)
    (hclass : (Fintype.card V : ℝ) ≤ sqrt D * log D)
    (hsmooth : sqrt D * p ≤ (smooth.card : ℝ)) :
    p / (2 * log D) ≤ ∑ j ∈ smooth, (P ^ t) i j := by
  have hlog := log_pos hD
  have hsqrt : 0 < sqrt D := sqrt_pos.2 (by linarith)
  have hn : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  calc
    p / (2 * log D) = (sqrt D * p) / (2 * (sqrt D * log D)) := by
      field_simp
    _ ≤ (smooth.card : ℝ) / (2 * Fintype.card V) :=
      (div_le_div_of_nonneg_left (mul_nonneg hsqrt.le hp) (by positivity)
        (mul_le_mul_of_nonneg_left hclass (by norm_num))).trans
          (div_le_div_of_nonneg_right hsmooth (by positivity))
    _ ≤ _ := subset_mass_ge_half_uniform P hrow hcol ht hcontract i smooth

end Qatlib.Papers.EllipticIsog10.MainResults
