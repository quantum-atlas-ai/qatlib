/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Products.DysonPerturb.GeneratorError

@[expose] public section

/-!
# Spectral distance under time-dependent Hamiltonian perturbations

[BerryEtAl2020Dyson], Lemma 1, Eq. (2), bounds the spectral distance of two time-ordered
quantum evolutions by the time integral of the spectral distance of their Hamiltonians.
The result below treats continuous finite-dimensional Hermitian Hamiltonians under the
same spectral norm and generator convention. It allows any ordered pair of endpoints.
Piecewise-continuous Hamiltonians and channel diamond-norm simulation estimates require
further arguments.

## References

* [Berry et al., 2020][BerryEtAl2020Dyson]
-/

set_option autoImplicit false

namespace Qatlib.Papers.TimeDepHamSim19.MainResults.ContinuousPerturbation

open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.DysonPerturb.GeneratorError
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- For continuous Hermitian Hamiltonians, the spectral distance of their ordered evolutions
is bounded by the integral of their instantaneous spectral distance. -/
theorem propagator_spectral_error (H G : ℝ → Matrix I I ℂ)
    (hH : Continuous H) (hG : Continuous G)
    (hHHermitian : ∀ u, (H u).IsHermitian) (hGHermitian : ∀ u, (G u).IsHermitian)
    (s t : ℝ) (hst : s ≤ t) :
    ‖orderedEvolution (fun u => Complex.I • H u) s t -
      orderedEvolution (fun u => Complex.I • G u) s t‖ ≤ ∫ u in s..t, ‖H u - G u‖ := by
  let A : ℝ → Matrix I I ℂ := fun u => Complex.I • H u
  let B : ℝ → Matrix I I ℂ := fun u => Complex.I • G u
  have hA : Continuous A := (continuous_const : Continuous (fun _ : ℝ => Complex.I)).smul hH
  have hB : Continuous B := (continuous_const : Continuous (fun _ : ℝ => Complex.I)).smul hG
  have hgen (u : ℝ) : ‖B u - A u‖ = ‖H u - G u‖ := by
    change ‖Complex.I • G u - Complex.I • H u‖ = _
    rw [← smul_sub, norm_smul, Complex.norm_I, one_mul, norm_sub_rev]
  have hb (u : ℝ) (_ : u ∈ Set.Ioc s t) :
      ‖orderedEvolution B u t * (B u - A u) * orderedEvolution A s u‖ ≤ ‖H u - G u‖ := by
    have hleft : ‖orderedEvolution B u t‖ ≤ 1 :=
      l2_norm_unitary_le_one (ordered_evolution_hermitian_unitary I G hG hGHermitian u t)
    have hright : ‖orderedEvolution A s u‖ ≤ 1 :=
      l2_norm_unitary_le_one (ordered_evolution_hermitian_unitary I H hH hHHermitian s u)
    calc
      _ ≤ ‖orderedEvolution B u t‖ * ‖B u - A u‖ * ‖orderedEvolution A s u‖ :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖B u - A u‖ * 1 := by gcongr
      _ = ‖H u - G u‖ := by simp only [one_mul, mul_one, hgen]
  change ‖orderedEvolution A s t - orderedEvolution B s t‖ ≤ _
  rw [ordered_evolution_sub_eq_integral A B hA hB s t]
  exact intervalIntegral.norm_integral_le_of_norm_le hst
    (Filter.Eventually.of_forall hb) ((hH.sub hG).norm.intervalIntegrable s t)

/-- Berry et al.'s Lemma 1 in the continuous finite-dimensional case, with initial time zero. -/
theorem source_lemma_one_continuous (H G : ℝ → Matrix I I ℂ)
    (hH : Continuous H) (hG : Continuous G)
    (hHHermitian : ∀ u, (H u).IsHermitian) (hGHermitian : ∀ u, (G u).IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖orderedEvolution (fun u => Complex.I • H u) 0 t -
      orderedEvolution (fun u => Complex.I • G u) 0 t‖ ≤ ∫ u in 0..t, ‖H u - G u‖ :=
  propagator_spectral_error H G hH hG hHHermitian hGHermitian 0 t ht

end Qatlib.Papers.TimeDepHamSim19.MainResults.ContinuousPerturbation
