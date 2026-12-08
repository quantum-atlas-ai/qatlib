module

import Qatlib.Papers.RandomFermEth15.MainResults.ProjectorCovariance

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
open Qatlib.Papers.RandomFermEth15.MainResults

namespace QatlibTests.RandomFermEth15

variable {Ω : Type*}

/-- Occupying the first of two modes gives the fixed particle trace for every orthogonal sample. -/
theorem two_mode_trace_eq_one (modes : Ω → Matrix (Fin 2) (Fin 2) ℝ)
    (horth : ∀ ω, (modes ω).transpose * modes ω = 1) (ω : Ω) :
    ∑ i : Fin 2, occupiedCorrelation modes {0} i i ω = 1 := by
  simpa using occupied_correlation_trace modes {0} horth ω

variable [MeasurableSpace Ω]

/-- The two off-diagonal entries of the actual one-particle correlation have the same variance. -/
theorem two_mode_covariance_transpose (μ : Measure Ω) [IsProbabilityMeasure μ]
    (modes : Ω → Matrix (Fin 2) (Fin 2) ℝ)
    (hmeas : ∀ i a, Measurable (fun ω => modes ω i a))
    (horth : ∀ ω, (modes ω).transpose * modes ω = 1) :
    cov[occupiedCorrelation modes {0} 0 1, occupiedCorrelation modes {0} 1 0; μ] =
      Var[occupiedCorrelation modes {0} 0 1; μ] :=
  covariance_transpose_eq_variance μ modes {0} hmeas horth 0 1

/-- Equation (13) already fails for one fermion in a random real orthonormal basis of two modes. -/
theorem eq_thirteen_fails_on_two_modes (μ : Measure Ω) [IsProbabilityMeasure μ]
    (modes : Ω → Matrix (Fin 2) (Fin 2) ℝ)
    (hmeas : ∀ i a, Measurable (fun ω => modes ω i a))
    (horth : ∀ ω, (modes ω).transpose * modes ω = 1) :
    ¬ ∀ i j k l,
      cov[occupiedCorrelation modes {0} i j, occupiedCorrelation modes {0} k l; μ] =
        printedCovariance ({0} : Finset (Fin 2)) i j k l :=
  printed_covariance_impossible μ modes {0} hmeas horth (Finset.singleton_nonempty 0)

end QatlibTests.RandomFermEth15
