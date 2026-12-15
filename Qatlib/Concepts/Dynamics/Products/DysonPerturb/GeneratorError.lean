/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.TimeEvolution.TimeOrderedEvolution

@[expose] public section

/-!
# Comparison of two time-ordered propagators

The difference of two propagators is the integral of the difference of their generators,
transported by the original propagators. This extends the comparison argument in
[TranEtAl2019PowerLaw], Appendix B, to continuous finite complex matrix fields. The identity
requires continuity and applies to general complex generators on oriented time intervals.

## References

* [Tran et al., 2019][TranEtAl2019PowerLaw]
-/

set_option autoImplicit false

namespace Qatlib.Concepts.DysonPerturb.GeneratorError

open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Duhamel identity for two continuous, time-dependent finite matrix generators. -/
theorem ordered_evolution_sub_eq_integral (A B : ℝ → Matrix I I ℂ)
    (hA : Continuous A) (hB : Continuous B) (s t : ℝ) :
    orderedEvolution A s t - orderedEvolution B s t =
      ∫ u in s..t, orderedEvolution B u t * (B u - A u) * orderedEvolution A s u := by
  have hd (u : ℝ) : HasDerivAt (fun v => orderedEvolution B v t * orderedEvolution A s v)
      (orderedEvolution B u t * (B u - A u) * orderedEvolution A s u) u := by
    convert! (orderedEvolution_hasDerivAt_start B hB t u).mul
      (orderedEvolution_hasDerivAt A hA s u) using 1
    noncomm_ring
  have hcB : Continuous (fun u => orderedEvolution B u t) :=
    continuous_iff_continuousAt.mpr fun u => (orderedEvolution_hasDerivAt_start B hB t u).continuousAt
  have hcA : Continuous (orderedEvolution A s) :=
    continuous_iff_continuousAt.mpr fun u => (orderedEvolution_hasDerivAt A hA s u).continuousAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (((hcB.mul (hB.sub hA)).mul hcA).intervalIntegrable s t)
  simpa only [orderedEvolution_self, one_mul, mul_one] using hi.symm

end Qatlib.Concepts.DysonPerturb.GeneratorError
