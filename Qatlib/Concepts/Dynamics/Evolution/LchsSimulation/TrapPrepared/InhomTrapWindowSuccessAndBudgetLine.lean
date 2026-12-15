/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.TrapPrepared.InhomTrapWindowSuccessAndBudgetStat
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.TrapPrepared.InhomTrapPreparedSolutionLine

@[expose] public section

/-!
# Success and access bounds for forced LCHS windows

`inhomogeneousTrapezoidWindowSuccessAndBudget` establishes a finite amplification-window
guarantee for the unified trapezoidal family. The iteration weights sum to one, weighted success
is at least `1 / 8`, and the compiled words satisfy explicit input and selection access bounds.

The mathematical background is described in [AnLiuLin2023].

## Main statements

* `inhomogeneousTrapezoidWindowSuccessAndBudget`: proves the finite-window success and access
  estimates.

## References

* [An et al., 2023][AnLiuLin2023]
-/

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding

set_option autoImplicit false

open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.TimeOrdered

namespace Qatlib.Concepts.LchsSimulation.TrapPrepared

open Matrix Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder

/-- Under the unified approximation hypotheses, the iteration weights sum to one, `m ≤ 2 * α / τ
+ 1`, weighted success is at least `1 / 8`, and each window word has at most `2 * m + 1`
input and selection accesses [AnLiuLin2023]. -/
theorem inhomogeneousTrapezoidWindowSuccessAndBudget :
    InhomogeneousTrapezoidWindowSuccessAndBudget := by
  intro I _ _ L H b s t ε τ K N Mt B P i₀ hL hH hPSD hHerm hst hB hP
    _hprep hK hN _hMt _hε hτ hετ
  (try dsimp only)
  intro hτx he
  let c := inhTrapUnifiedCoeff b s t K N Mt
  let V := inhTrapUnifiedUnitary L H s t K N Mt B P
  let x := orderedForcedSolution (fun u => L u+Complex.I • H u) b s (B *ᵥ Ket i₀) t
  let y := (∑ j, c j • V j) *ᵥ (B *ᵥ Ket i₀)
  have hα := inhTrap_unified_mass_pos b s t K N Mt hst hK hN
  have hV := inhTrap_unified_unitary L H s t K N Mt B P hL hH hPSD hHerm hB hP
  have hm := static_lchs_window_bound (coefficientMass c) τ hα hτ
  refine ⟨(static_lchs_iteration_weight_distribution _ hm.1).2, hm.2, ?_⟩
  intro j₀
  constructor
  · have hnorm : τ/2 ≤ ‖toEuclidean_fromVec y‖ := by
      have hh := abs_norm_sub_norm_le (toEuclidean_fromVec x) (toEuclidean_fromVec y)
      have hdiff : ‖toEuclidean_fromVec x - toEuclidean_fromVec y‖ ≤ ε := by
        rw [norm_sub_rev]
        simpa only [toEuclidean_fromVec, WithLp.toLp_sub] using! he
      have hh' := (le_abs_self _).trans (hh.trans hdiff)
      linarith
    apply static_lchs_window_success_of_initial_mass I (N+N*(Mt+1)) c V B j₀ i₀ τ hα hV hB hτ
    rw [static_lchs_label_probability]
    have heq : MeasureProb (staticLchsDataBranch j₀
        (Run (preparedMark (Finset.univ.filter (fun z : Fin (N+N*(Mt+1)) × I => z.1 = j₀)))
          (staticLchsCompile c V B j₀ i₀ 0) (Ket (j₀,i₀)))) Finset.univ =
        ‖toEuclidean_fromVec (staticLchsDataBranch j₀
          (Run (preparedMark (Finset.univ.filter (fun z : Fin (N+N*(Mt+1)) × I => z.1 = j₀)))
            (staticLchsCompile c V B j₀ i₀ 0) (Ket (j₀,i₀))))‖^2 := by
      rw [norm_toEuclidean_fromVec_sq]; rfl
    rw [heq, Real.sqrt_sq (norm_nonneg _),
      static_lchs_initial_data_branch_raw I (N+N*(Mt+1)) c V B j₀ i₀ hα hV hB]
    simp only [toEuclidean_fromVec, WithLp.toLp_smul, norm_smul, norm_inv,
      Complex.norm_real]
    rw [Real.norm_of_nonneg hα.le]
    change τ/(2*coefficientMass c) ≤ (coefficientMass c)⁻¹ * ‖toEuclidean_fromVec y‖
    calc
      τ/(2*coefficientMass c) = (τ/2)/(coefficientMass c) := by ring
      _ ≤ ‖toEuclidean_fromVec y‖ / coefficientMass c := div_le_div_of_nonneg_right hnorm hα.le
      _ = _ := by ring
  · intro j
    exact static_lchs_window_actual_access_budget I (N+N*(Mt+1)) c V B j₀ i₀ hα hV hB _ j

end Qatlib.Concepts.LchsSimulation.TrapPrepared
