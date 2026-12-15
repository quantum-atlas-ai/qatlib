/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Discrete.Graphs.GraphModelMath.SrgQuotient.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The case-two leading block in strongly regular graph search

The leading matrix in [Janmark, Meyer and Wong, Eqs. (7)–(9)](
https://arxiv.org/abs/1403.2228v2) is written in the marked, uniform unmarked, and
transverse coordinates. This module solves its exact critical-rate equation, derives the
substitution from the parameters of an actual strongly regular graph, and bounds the
normalized marked component of the degenerate eigenvector. The leading block retains no
finite-time comparison with the full transformed graph Hamiltonian.
-/

@[expose] public section

namespace Qatlib.Concepts.SrgSearch

open Matrix
open scoped BigOperators

/-- Exact coupling rate that makes the marked–transverse block resonant with the
uniform unmarked level, for positive degree and gap parameter greater than one. -/
noncomputable def criticalCoupling (k a : ℝ) : ℝ := a / (k * (a - 1))

/-- Case-two leading three-cell matrix. The gap parameter is `k - ℓ + μ` in the
strongly regular graph model. -/
noncomputable def caseTwoLeading (k a γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, 0, -γ * Real.sqrt k; 0, -γ * k, 0; -γ * Real.sqrt k, 0, -γ * (k - a)]

/-- Unnormalized eigenvector in the marked–transverse block. -/
noncomputable def caseTwoDirection (k a : ℝ) : Fin 3 → ℝ :=
  ![a / Real.sqrt k, 0, 1]

/-- At the critical coupling the explicit leading direction has the same eigenvalue
as the uniform unmarked level of the leading matrix. -/
theorem case_two_leading_direction {k a : ℝ} (hk : 0 < k) (ha : 1 < a) :
    (caseTwoLeading k a (criticalCoupling k a)).mulVec (caseTwoDirection k a) =
      fun i => (-criticalCoupling k a * k) * caseTwoDirection k a i := by
  let γ := criticalCoupling k a
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hsq : (Real.sqrt k) ^ 2 = k := Real.sq_sqrt hk.le
  have ha0 : a - 1 ≠ 0 := ne_of_gt (sub_pos.mpr ha)
  have hγ : γ * k * (a - 1) = a := by
    unfold γ criticalCoupling
    field_simp
  have hsqγ := congrArg (fun x : ℝ => γ * x) hsq
  funext i
  change (caseTwoLeading k a γ).mulVec (caseTwoDirection k a) i =
    (-γ * k) * caseTwoDirection k a i
  fin_cases i
  · change (caseTwoLeading k a γ).mulVec (caseTwoDirection k a) 0 = _
    simp [caseTwoLeading, caseTwoDirection, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp [hs.ne']
    nlinarith only [hγ, hsqγ]
  · simp [caseTwoLeading, caseTwoDirection, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [caseTwoLeading, caseTwoDirection, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp [hs.ne']
    ring

/-- The exact real parameter relation used to substitute the SRG vertex count into the
leading block. Positive nonneighbor count and common-neighbor count justify the
natural-subtraction casts. -/
theorem srg_gap_product {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ)
    (hb : 0 < n - k - 1) (hμ : 0 < μ) :
    (k : ℝ) * ((k : ℝ) - ℓ + μ - 1) = ((n : ℝ) - 1) * μ := by
  have hp := Qatlib.Foundations.GraphModelMath.SrgQuotient.parameter_identity G h (by omega)
  have hl : 0 < k - ℓ - 1 := by
    by_contra! hz
    have hz0 : k - ℓ - 1 = 0 := by omega
    rw [hz0, Nat.mul_zero] at hp
    exact (Nat.ne_of_gt (Nat.mul_pos hb hμ)) hp.symm
  have hcast := congrArg (fun x : ℕ => (x : ℝ)) hp
  simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ k - ℓ by omega),
    Nat.cast_sub (show ℓ ≤ k by omega), Nat.cast_sub (show 1 ≤ n - k by omega),
    Nat.cast_sub (show k ≤ n by omega), Nat.cast_one] at hcast
  nlinarith only [hcast]

/-- The resonant coupling of the leading block expressed using actual SRG parameters. -/
theorem srg_critical_coupling {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ)
    (hk : 0 < k) (hb : 0 < n - k - 1) (hμ : 0 < μ) :
    criticalCoupling k ((k : ℝ) - ℓ + μ) = 1 / k + 1 / (((n : ℝ) - 1) * μ) := by
  have hprod := srg_gap_product G h hb hμ
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hμR : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hpos : 0 < ((n : ℝ) - 1) * μ := mul_pos (sub_pos.mpr hnR) hμR
  unfold criticalCoupling
  rw [hprod]
  field_simp [ne_of_gt hkR, ne_of_gt hpos]
  nlinarith only [hprod]

/-- The marked component of the normalized resonant direction at ratio `x`. -/
noncomputable def normalizedMarked (x : ℝ) : ℝ :=
  x / Real.sqrt (1 + x ^ 2)

/-- The proposed marked and transverse components have total squared mass one. -/
theorem normalized_marked_transverse_mass (x : ℝ) :
    normalizedMarked x ^ 2 + (1 / Real.sqrt (1 + x ^ 2)) ^ 2 = 1 := by
  rw [normalizedMarked, div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity)]
  rw [one_pow, add_comm, div_self (ne_of_gt (by positivity))]

/-- The normalized direction in the marked and transverse coordinates. -/
noncomputable def normalizedCaseTwoDirection (k a : ℝ) : Fin 3 → ℝ :=
  let x := a / Real.sqrt k
  ![normalizedMarked x, 0, 1 / Real.sqrt (1 + x ^ 2)]

/-- The normalized direction has unit squared mass and is an eigenvector
of the critical leading matrix. -/
theorem normalized_case_two_eigenvector {k a : ℝ} (hk : 0 < k) (ha : 1 < a) :
    (∑ i, normalizedCaseTwoDirection k a i ^ 2) = 1 ∧
    (caseTwoLeading k a (criticalCoupling k a)).mulVec (normalizedCaseTwoDirection k a) =
      fun i => (-criticalCoupling k a * k) * normalizedCaseTwoDirection k a i := by
  constructor
  · simpa [normalizedCaseTwoDirection, Fin.sum_univ_three] using
      normalized_marked_transverse_mass (a / Real.sqrt k)
  · have hscale : normalizedCaseTwoDirection k a =
        (1 / Real.sqrt (1 + (a / Real.sqrt k) ^ 2)) • caseTwoDirection k a := by
      funext i
      fin_cases i <;> simp [normalizedCaseTwoDirection, caseTwoDirection, normalizedMarked,
        div_eq_mul_inv, mul_comm]
    rw [hscale, Matrix.mulVec_smul, case_two_leading_direction hk ha]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The deficit of the normalized marked amplitude is at most half the inverse squared ratio. -/
theorem normalized_marked_deficit {x : ℝ} (hx : 0 < x) :
    0 ≤ 1 - normalizedMarked x ∧ 1 - normalizedMarked x ≤ 1 / (2 * x ^ 2) := by
  let s := Real.sqrt (1 + x ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsq : s ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hxs : x ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hprod : (s - x) * (s + x) = 1 := by nlinarith only [hsq]
  change 0 ≤ 1 - x / s ∧ 1 - x / s ≤ 1 / (2 * x ^ 2)
  constructor
  · exact sub_nonneg.mpr ((div_le_one hs).mpr hxs)
  · have hden : 0 < s * (s + x) := mul_pos hs (add_pos hs hx)
    have hh : 2 * x ^ 2 ≤ s * (s + x) := by
      calc
        2 * x ^ 2 = x * (x + x) := by ring
        _ ≤ s * (s + x) := mul_le_mul hxs (add_le_add hxs le_rfl)
          (add_nonneg hx.le hx.le) hs.le
    calc
      1 - x / s = 1 / (s * (s + x)) := by
        field_simp [hs.ne', (add_pos hs hx).ne']
        nlinarith only [hprod]
      _ ≤ 1 / (2 * x ^ 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hh

end Qatlib.Concepts.SrgSearch
