/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SourceModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Iterative qubitization and the shared-frequency convention

Theorem 3 is on page 13 of arXiv:2312.05371v1. The argument cites
[25] and [26] for Eq. (48). Equation (50) divides only the free system
mass by `m`. Earlier versions of the scalar cost interface divided both
free masses by `m`.

The expression `theorem3QueryBound` is the tighter result of multiplying
the per-pulse expression at time `t/ν` by `mν`. Each time-dependent term
in Eqs. (45) and (51) has one more factor of `ν`. The module
`PhysicalQueries` derives both relations for the physical normalization.
-/

set_option autoImplicit false
noncomputable section

open Matrix Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.RepeatedLind23.MainResults
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder Kronecker

namespace Qatlib.Papers.RepeatedLind23.MainResults.IterativeQubitization

/-- Tight scalar assembly at a common per-pulse precision. The inputs are
the unshared system mass, interaction masses and bath masses. -/
def theorem3QueryBound {m : ℕ} (hm : 0 < m) (α0 αI ω : Fin m → ℝ) (ν : ℕ)
    (t ε : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (fun n =>
      (α0 n + (m : ℝ) * ω n) * t
        + αI n * (m : ℝ) * Real.sqrt ((ν : ℝ) * t)
        + (m : ℝ) * (ν : ℝ) * qsvtLogFactor ε)

/-- Comparison of the original shared-frequency cost with the tighter
scalar expression. The constant is one when the bath masses are
nonnegative. For an actual word and the allocated precision, see
`Signal.implement` and `Signal.totals`. -/
theorem theorem3_iterative_qubitization_complexity :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (hm : 0 < m) (α0 αI ω : Fin m → ℝ) (ν : ℕ) (t ε : ℝ),
        0 < t → 0 < ν → 0 < ε →
        (∀ n, 0 ≤ ω n) →
        iterativeQubitizationCount hm α0 αI ω ν t ε ≤
          C * theorem3QueryBound hm α0 αI ω ν t ε := by
  refine ⟨1, one_pos, ?_⟩
  intro m hm α0 αI ω ν t ε ht hν hε hω
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hν0 : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hM : (0 : ℝ) ≤ (m : ℝ) * (ν : ℝ) := le_of_lt (mul_pos hm0 hν0)
  -- The time rescaling identity: `mν · √(ν/t) · (t/ν) = m·√(νt)`.
  have hsqrt : (m : ℝ) * (ν : ℝ) * (Real.sqrt ((ν : ℝ) / t) * (t / (ν : ℝ)))
      = (m : ℝ) * Real.sqrt ((ν : ℝ) * t) := by
    have hνt_nonneg : (0 : ℝ) ≤ (ν : ℝ) := le_of_lt hν0
    have ht_nonneg : (0 : ℝ) ≤ t := le_of_lt ht
    have hL : (0 : ℝ) ≤ (m : ℝ) * (ν : ℝ) *
        (Real.sqrt ((ν : ℝ) / t) * (t / (ν : ℝ))) := by positivity
    have hR : (0 : ℝ) ≤ (m : ℝ) * Real.sqrt ((ν : ℝ) * t) := by positivity
    refine (sq_eq_sq₀ hL hR).mp ?_
    have h1 : Real.sqrt ((ν : ℝ) / t) ^ 2 = (ν : ℝ) / t :=
      Real.sq_sqrt (div_nonneg hνt_nonneg ht_nonneg)
    have h2 : Real.sqrt ((ν : ℝ) * t) ^ 2 = (ν : ℝ) * t :=
      Real.sq_sqrt (mul_nonneg hνt_nonneg ht_nonneg)
    calc
      ((m : ℝ) * (ν : ℝ) * (Real.sqrt ((ν : ℝ) / t) * (t / (ν : ℝ)))) ^ 2
          = (m : ℝ) ^ 2 * (ν : ℝ) ^ 2 * (Real.sqrt ((ν : ℝ) / t)) ^ 2
              * (t / (ν : ℝ)) ^ 2 := by ring
      _ = (m : ℝ) ^ 2 * (ν : ℝ) ^ 2 * ((ν : ℝ) / t) * (t / (ν : ℝ)) ^ 2 := by
        rw [h1]
      _ = (m : ℝ) ^ 2 * ((ν : ℝ) * t) := by
        field_simp
      _ = (m : ℝ) ^ 2 * (Real.sqrt ((ν : ℝ) * t)) ^ 2 := by rw [h2]
      _ = ((m : ℝ) * Real.sqrt ((ν : ℝ) * t)) ^ 2 := by ring
  -- Pointwise comparison of the per-map budget with the tighter scalar bound.
  have key : ∀ n : Fin m,
      (m : ℝ) * (ν : ℝ) *
          (stepAlphaNorm (α0 n) (αI n) (ω n) m ν t * (t / (ν : ℝ)) + qsvtLogFactor ε)
        ≤ (α0 n + (m : ℝ) * ω n) * t
            + αI n * (m : ℝ) * Real.sqrt ((ν : ℝ) * t)
            + (m : ℝ) * (ν : ℝ) * qsvtLogFactor ε := by
    intro n
    have hB : (m : ℝ) * (ν : ℝ) * ((1 / (m : ℝ)) * (α0 n + ω n) * (t / (ν : ℝ)))
        = t * (α0 n + ω n) := by
      field_simp
    have hexp : (m : ℝ) * (ν : ℝ) *
          (stepAlphaNorm (α0 n) (αI n) (ω n) m ν t * (t / (ν : ℝ)) + qsvtLogFactor ε)
        = (m : ℝ) * (ν : ℝ) * (Real.sqrt ((ν : ℝ) / t) * αI n * (t / (ν : ℝ)))
          + (m : ℝ) * (ν : ℝ) * ((1 / (m : ℝ)) * (α0 n + ω n) * (t / (ν : ℝ)))
          + (m : ℝ) * (ν : ℝ) * qsvtLogFactor ε := by
      unfold stepAlphaNorm
      ring
    rw [hexp]
    have hA' : (m : ℝ) * (ν : ℝ) * (Real.sqrt ((ν : ℝ) / t) * αI n * (t / (ν : ℝ)))
        = (m : ℝ) * Real.sqrt ((ν : ℝ) * t) * αI n := by
      rw [show (m : ℝ) * (ν : ℝ) * (Real.sqrt ((ν : ℝ) / t) * αI n * (t / (ν : ℝ)))
          = ((m : ℝ) * (ν : ℝ) * (Real.sqrt ((ν : ℝ) / t) * (t / (ν : ℝ)))) * αI n
            by ring]
      rw [hsqrt]
    rw [hA', hB]
    have h1 : t * (α0 n + ω n) ≤ (α0 n + (m : ℝ) * ω n) * t := by
      rw [mul_comm (α0 n + (m : ℝ) * ω n) t]
      exact mul_le_mul_of_nonneg_left (by nlinarith [hω n, hm1]) (le_of_lt ht)
    have h2 : (m : ℝ) * Real.sqrt ((ν : ℝ) * t) * αI n
        = αI n * (m : ℝ) * Real.sqrt ((ν : ℝ) * t) := by ring
    linarith [h1, h2]
  -- Reassemble `q_PS = mν · max_n step_n` and apply the pointwise bound.
  have hsup : (m : ℝ) * (ν : ℝ) *
        (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (fun n => stepAlphaNorm (α0 n) (αI n) (ω n) m ν t * (t / (ν : ℝ))
            + qsvtLogFactor ε)
      = (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (fun n => (m : ℝ) * (ν : ℝ) *
            (stepAlphaNorm (α0 n) (αI n) (ω n) m ν t * (t / (ν : ℝ))
              + qsvtLogFactor ε)) :=
    Finset.mul₀_sup' hM _ _ _
  unfold iterativeQubitizationCount qubitizationStepQueries theorem3QueryBound
  rw [hsup]
  apply Finset.sup'_le
  intro n _
  exact le_trans (key n) (by
    simpa using (Finset.le_sup' (f := fun n =>
      (α0 n + (m : ℝ) * ω n) * t
        + αI n * (m : ℝ) * Real.sqrt ((ν : ℝ) * t)
        + (m : ℝ) * (ν : ℝ) * qsvtLogFactor ε) (Finset.mem_univ n)))

/-- Nonnegativity of the original shared-frequency scalar under
nonnegative input masses. -/
theorem stepAlphaNorm_nonneg (α0 αI ω : ℝ) (m ν : ℕ) (t : ℝ)
    (hα0 : 0 ≤ α0) (hαI : 0 ≤ αI) (hω : 0 ≤ ω) (hm : 0 < m) (_ht : 0 < t) :
    0 ≤ stepAlphaNorm α0 αI ω m ν t := by
  unfold stepAlphaNorm
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hs : 0 ≤ Real.sqrt ((ν : ℝ) / t) := Real.sqrt_nonneg _
  have h1 : 0 ≤ Real.sqrt ((ν : ℝ) / t) * αI := mul_nonneg hs hαI
  have h2 : 0 ≤ (1 / (m : ℝ)) * (α0 + ω) :=
    mul_nonneg (le_of_lt (one_div_pos.mpr hm0)) (add_nonneg hα0 hω)
  linarith

end Qatlib.Papers.RepeatedLind23.MainResults.IterativeQubitization
