/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.FinitePreparation

@[expose] public section

/-!
# A rank-changing endpoint of quantum Fisher information

[Example 1 of Šafránek's second arXiv submission](https://arxiv.org/pdf/1612.04581v2#page=4)
uses the density matrix with diagonal probabilities `sin² t` and `cos² t`.
At zero, its spectral QFI in the convention of Eq. (4) is zero. The squared
Bures distance defined using root fidelity gives metric coefficient one.
-/

namespace Qatlib.Papers.BuresRank16.MainResults

open Filter Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open scoped BigOperators ComplexOrder Topology

set_option autoImplicit false
set_option warningAsError true

/-- The two actual eigenvalues in the computational basis, in the order used in the paper. -/
noncomputable def populations (t : ℝ) : Fin 2 → ℝ :=
  ![Real.sin t ^ 2, Real.cos t ^ 2]

/-- The physical density matrix in Eq. (10). -/
noncomputable def purityDensity (t : ℝ) : Operator 2 :=
  diagDensity (populations t)

/-- The diagonal populations are nonnegative and sum to one at every parameter. -/
theorem populations_isProbVector (t : ℝ) : IsProbVector (populations t) := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact sq_nonneg (Real.sin t)
    · exact sq_nonneg (Real.cos t)
  · rw [Fin.sum_univ_two]
    exact Real.sin_sq_add_cos_sq t

/-- Every point of the curve is a native positive semidefinite density matrix of trace one. -/
theorem purity_density_isDensity (t : ℝ) : IsDensityOperator (purityDensity t) :=
  FinitePreparation.diagonal_density (populations_isProbVector t)

/-- At the base point, the statement concerns the rank-one state supported on the second coordinate. -/
theorem purity_density_zero_rank : (purityDensity 0).rank = 1 := by
  classical
  rw [purityDensity, diagDensity, Matrix.rank_diagonal]
  let e : {i : Fin 2 // (populations 0 i : ℂ) ≠ 0} ≃ {i : Fin 2 // i = 1} :=
    Equiv.subtypeEquivRight fun i => by
      fin_cases i <;> simp [populations]
  rw [Fintype.card_congr e, Fintype.card_subtype_eq]

/-- Both nonzero trigonometric populations give full rank. -/
theorem purity_density_rank_two {t : ℝ} (hs : Real.sin t ≠ 0) (hc : Real.cos t ≠ 0) :
    (purityDensity t).rank = 2 := by
  classical
  rw [purityDensity, diagDensity, Matrix.rank_diagonal]
  have h (i : Fin 2) : (populations t i : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    fin_cases i
    · exact pow_ne_zero 2 hs
    · exact pow_ne_zero 2 hc
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv h)]
  simp

/-- Cosine stays positive near the source's base point. -/
private theorem eventually_positive_cos :
    ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), 0 < Real.cos t := by
  have h : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (0 : ℝ) < Real.cos t :=
    ContinuousAt.eventually_lt continuousAt_const Real.continuous_cos.continuousAt (by simp)
  exact h.filter_mono nhdsWithin_le_nhds

/-- The source state has rank two at every point in a punctured neighborhood of zero. -/
theorem purity_density_eventually_rank_two :
    ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), (purityDensity t).rank = 2 := by
  have hsin := Real.tendsto_sin_div_nhdsNE_zero.eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0)
  filter_upwards [hsin, eventually_positive_cos] with t hquot hcos
  refine purity_density_rank_two ?_ hcos.ne'
  intro hs
  exact hquot (by simp [hs])

section Differential

open scoped Matrix.Norms.Elementwise

/-- The derivative at zero of the full complex matrix in Eq. (10) vanishes. -/
theorem purity_density_hasDerivAt_zero : HasDerivAt purityDensity 0 0 := by
  have hs : HasDerivAt (fun t : ℝ => Complex.sin (t : ℂ) ^ 2) 0 0 := by
    simpa using HasDerivAt.ofReal_comp ((Real.hasDerivAt_sin 0).pow 2)
  have hc : HasDerivAt (fun t : ℝ => Complex.cos (t : ℂ) ^ 2) 0 0 := by
    simpa using HasDerivAt.ofReal_comp ((Real.hasDerivAt_cos 0).pow 2)
  change HasDerivAt (fun t => fun i j : Fin 2 => purityDensity t i j)
    (fun _ _ : Fin 2 => (0 : ℂ)) 0
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [purityDensity, diagDensity, populations] <;>
    first | exact hs | exact hc | exact hasDerivAt_const (0 : ℝ) (0 : ℂ)

/-- The derivative matrix at zero, used directly in the QFI summand. -/
theorem purity_density_deriv_zero : deriv purityDensity 0 = 0 :=
  purity_density_hasDerivAt_zero.deriv

/-- The single-parameter spectral QFI in Eq. (4), omitting terms of zero total population. -/
noncomputable def spectralQFI (t : ℝ) : ℝ :=
  2 * ∑ i : Fin 2, ∑ j : Fin 2,
    if 0 < populations t i + populations t j then
      ((deriv purityDensity t i j) * (deriv purityDensity t j i)).re /
        (populations t i + populations t j)
    else 0

/-- The vanishing eigenvalue pair is excluded by the strict denominator condition at zero. -/
theorem zero_population_pair_is_excluded : ¬ 0 < populations 0 0 + populations 0 0 := by
  simp [populations]

/-- All included summands vanish at zero, with the zero denominator explicitly skipped. -/
theorem spectral_qfi_zero : spectralQFI 0 = 0 := by
  simp [spectralQFI, purity_density_deriv_zero]

/-- A Hermitian SLD for the derivative matrix, with the normalization of Eq. (2). -/
def IsSLD (t : ℝ) (L : Operator 2) : Prop :=
  L.IsHermitian ∧ (1 / 2 : ℂ) • (L * purityDensity t + purityDensity t * L) = deriv purityDensity t

/-- Eq. (2) admits the zero SLD at the base point. -/
theorem zero_is_sld : IsSLD 0 0 := by
  simp [IsSLD, purity_density_deriv_zero, Matrix.IsHermitian]

/-- The one-parameter specialization of Eq. (3) evaluated on an SLD. -/
noncomputable def sldInformation (t : ℝ) (L : Operator 2) : ℝ :=
  (Matrix.trace (L * L * purityDensity t)).re

/-- The zero SLD witness also gives zero information in Eq. (3). -/
theorem zero_sld_information : sldInformation 0 0 = 0 := by
  simp [sldInformation]

/-- All Hermitian SLD solutions give the same zero information at the base point. -/
theorem sld_information_zero {L : Operator 2} (h : IsSLD 0 L) :
    sldInformation 0 L = 0 := by
  have hhalf : (1 / 2 : ℂ) • (L * purityDensity 0 + purityDensity 0 * L) = 0 :=
    h.2.trans purity_density_deriv_zero
  have ha : L * purityDensity 0 + purityDensity 0 * L = 0 :=
    (smul_eq_zero.mp hhalf).resolve_left (by norm_num)
  have ht : (2 : ℂ) * Matrix.trace (L * L * purityDensity 0) = 0 := by
    calc
      _ = Matrix.trace (L * (L * purityDensity 0 + purityDensity 0 * L)) := by
        rw [mul_add, Matrix.trace_add, ← Matrix.mul_assoc L L (purityDensity 0),
          Matrix.trace_mul_cycle' L (purityDensity 0) L,
          ← Matrix.mul_assoc L L (purityDensity 0), two_mul]
      _ = 0 := by simp [ha]
  have : Matrix.trace (L * L * purityDensity 0) = 0 :=
    (mul_eq_zero.mp ht).resolve_left (by norm_num)
  simp [sldInformation, this]

end Differential

/-- The native root fidelity of any two states of Eq. (10) is the sum of absolute products. -/
theorem purity_root_fidelity (s t : ℝ) :
    Froot (purityDensity s) (purityDensity t) =
      |Real.sin s * Real.sin t| + |Real.cos s * Real.cos t| := by
  have h := (g1 2 (purityDensity s) (purityDensity t) (purity_density_isDensity s)
    (purity_density_isDensity t)).2.2.2.2.2.1
      (populations s) (populations t) (populations_isProbVector s) (populations_isProbVector t)
  rw [show Froot (purityDensity s) (purityDensity t) =
      ∑ i, Real.sqrt (populations s i * populations t i) from h, Fin.sum_univ_two]
  change Real.sqrt (Real.sin s ^ 2 * Real.sin t ^ 2) +
    Real.sqrt (Real.cos s ^ 2 * Real.cos t ^ 2) = _
  simp only [← mul_pow, Real.sqrt_sq_eq_abs]

/-- The native fidelity amplitude from the base state is the absolute value of cosine. -/
theorem root_fidelity_zero (t : ℝ) :
    Froot (purityDensity 0) (purityDensity t) = |Real.cos t| := by
  simp [purity_root_fidelity]

/-- The paper's Eq. (6) uses the square of the native root fidelity. -/
noncomputable def sourceFidelity (s t : ℝ) : ℝ :=
  (Froot (purityDensity s) (purityDensity t)) ^ 2

/-- The square root of the paper's squared fidelity agrees with the native root fidelity. -/
theorem sqrt_source_fidelity (s t : ℝ) :
    Real.sqrt (sourceFidelity s t) = Froot (purityDensity s) (purityDensity t) := by
  rw [sourceFidelity, Real.sqrt_sq_eq_abs, abs_of_nonneg (Froot_nonneg _ _)]

/-- The squared Bures distance of Eq. (7), using the native amplitude. -/
noncomputable def buresDistanceSquared (s t : ℝ) : ℝ :=
  2 * (1 - Froot (purityDensity s) (purityDensity t))

/-- The finite squared distance from the base point, evaluated at the actual second state. -/
theorem bures_distance_squared_zero (t : ℝ) :
    buresDistanceSquared 0 t = 2 * (1 - |Real.cos t|) := by
  simp [buresDistanceSquared, root_fidelity_zero]

/-- The source Bures metric quotient along the unmodified density path. -/
noncomputable def buresQuotient (t : ℝ) : ℝ :=
  buresDistanceSquared 0 t / t ^ 2

/-- In the punctured region of positive cosine, the quotient is a squared sinc at half the angle. -/
theorem bures_quotient_half_angle {t : ℝ} (ht : t ≠ 0) (hc : 0 ≤ Real.cos t) :
    buresQuotient t = (Real.sin (t / 2) / (t / 2)) ^ 2 := by
  rw [buresQuotient, bures_distance_squared_zero, abs_of_nonneg hc]
  have h : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have htwo : 2 * (t / 2) = t := by ring
    simpa only [htwo] using Real.cos_two_mul_eq_one_sub (t / 2)
  rw [h]
  field_simp [ht]
  ring

/-- The positive rescaling by one half preserves convergence in the punctured neighborhood of zero. -/
private theorem half_tendsto_punctured_zero :
    Tendsto (fun t : ℝ => t / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  have hc : Continuous (fun t : ℝ => t / 2) := continuous_id.div_const 2
  refine ⟨?_, ?_⟩
  · simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_ne_zero ht (by norm_num)

/-- The exact state-pair Bures quotient converges to the metric coefficient one. -/
theorem bures_quotient_tendsto :
    Tendsto buresQuotient (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hs := Real.tendsto_sin_div_nhdsNE_zero.comp half_tendsto_punctured_zero
  have hpow : Tendsto (fun t : ℝ => (Real.sin (t / 2) / (t / 2)) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using hs.pow 2
  refine Tendsto.congr' ?_ hpow
  filter_upwards [self_mem_nhdsWithin, eventually_positive_cos] with t ht hc
  exact (bures_quotient_half_angle ht hc.le).symm

/-- Eq. (9) gives four times the metric coefficient, so the endpoint Bures value is four. -/
theorem four_bures_quotient_tendsto :
    Tendsto (fun t : ℝ => 4 * buresQuotient t) (𝓝[≠] (0 : ℝ)) (𝓝 (4 : ℝ)) := by
  simpa using bures_quotient_tendsto.const_mul 4

/-- At the rank-changing endpoint the spectral and four-times-Bures values are zero and four. -/
theorem rank_change_endpoint :
    spectralQFI 0 = 0 ∧
      Tendsto (fun t : ℝ => 4 * buresQuotient t) (𝓝[≠] (0 : ℝ)) (𝓝 (4 : ℝ)) :=
  ⟨spectral_qfi_zero, four_bures_quotient_tendsto⟩

end Qatlib.Papers.BuresRank16.MainResults
