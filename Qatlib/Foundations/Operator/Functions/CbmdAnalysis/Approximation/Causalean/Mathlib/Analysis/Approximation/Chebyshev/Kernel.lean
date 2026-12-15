/-
Copyright (c) 2026 Jiyuan Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiyuan Tan, Qatlib Contributors
Adapted from https://github.com/Jiyuan-Tan/CausalSmith@e298f64
-/

module

public import Mathlib.Tactic.NormNum.Parity
public import Qatlib.Foundations.Operator.Functions.CbmdAnalysis.Approximation.Causalean.Mathlib.Analysis.Approximation.Chebyshev.KernelPart1
public import Qatlib.Foundations.Operator.Functions.CbmdAnalysis.Approximation.Causalean.Mathlib.Analysis.Approximation.Chebyshev.KernelPart2

@[expose] public section

/-!
# Jackson kernel interface

This module imports the raw and normalized Jackson kernel development from `KernelPart1` and
`KernelPart2`. Together these provide the continuous kernel, exact normalization, moment
estimates, and trigonometric degree bounds used by the approximation infrastructure associated
with [WangEtAl2026].

## Main statements

* `jraw_eq_chebyshev`: Represent the raw kernel by a Chebyshev polynomial.
* `jackson_integral_eq_one`: Normalize the kernel on `[-π, π]`.
* `jackson_isTrigPolyLE`: Bound its trigonometric degree.

## References

* [Wang et al., 2026][WangEtAl2026]
-/

namespace Qatlib.Foundations.CbmdAnalysis.Approximation

end Qatlib.Foundations.CbmdAnalysis.Approximation
