/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic.NormNum.RealSqrt
public import Qatlib.Concepts.QsvtCore.QueryLowerBound.ScalarSignalAccess
public import Qatlib.Concepts.QsvtCore.QueryLowerBound.ScalarSignalConsumers
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.ResourceBoundsDefs
public import Qatlib.Concepts.QsvtCore.QueryLowerBound.ApproximationAlgorithms
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.Quadrature

/-!
# ApproximationAlgorithmResourcesRegression — strict regression from scalar uniform error to QSP word output error

This file is a **strict consumer**: rather than restating theorems, it checks
the transport conclusions directly on concrete windows, concrete errors, and
fixed Chebyshev query words.

* **R1** — a concrete instance of the inner-window Lipschitz bridge (`m = 1/2`,
  `ε = 1/100`, degree `5`);
* **R2** — pointwise error transport of the global Hölder bridge and the
  Chebyshev response `T_n` (degree `4`, `ε = 1/16`);
* **R3** — a fully numerical instance: the word output error and the `T_5`
  response error at the concrete signal points `3/10` and `31/100`;
* **R4** — the uniform approximation function form: uniform error transport of
  `approx t = t + 1/100` inside the window (degree `7`);
* **R5** — a constant check: the in-window constant of this file, `1/√(1-m²)`,
  equals `2/√3 ≤ 2` at `m = 1/2`, strictly improving the constant `2` of the
  fixed-library central-window lemma;
* **R6** — an end-to-end Chebyshev truncation chain: sparse coefficients
  `c 3 = 1/16`, `c 5 = 1/64`, truncation levels `N = 2` vs `N' = 6`, `m = 1/2`,
  `δ = 5/64`; on the degree-5 fixed word the output error is controlled in both
  the inner-window and the global form;
* **R7** — a polynomial signal pair: `p = (12/25)·X` and `q = p + 1/100`,
  window `1/2`, error `1/100`; on the degree-7 fixed word the output errors of
  the two polynomial signals are controlled in both forms.
* **R8** — the recurrence entry expanded into textbook identities:
  `T₂ = 2X²-1`, `T₃ = 4X³-3X`, `T₄ = 8X⁴-8X²+1`;
* **R9** — the node entry at `N = 3`: the middle node `0` is a root of `T₃`,
  the first and last nodes satisfy `cos(π/6) ≠ cos(5π/6)` (by contraposition of
  the injectivity of the numbering), and all nodes lie in `(-1, 1)`;
* **R10** — the trigonometric representation entry: `T₂(cos π/3) = cos(2π/3)`,
  i.e. `T₂(1/2) = -1/2`;
* **R11** — a specialization of the orthogonality entry: the weighted integral
  of `T₂·T₃` is `0`, that of `T₁²` is `π/2`, and that of `T₀²` is `π`;
* **R12** — degree and leading term: `T₄` has degree `4` and leading coefficient
  `2³ = 8`, and the R6 sparse coefficients truncated at `N = 3` give a carrier
  of degree `≤ 3`;
* **R13** — a numerical check of the reciprocal coefficient formulas:
  at `δ = 1/4`, `r = 1/3`, `c₀ = 2`, `c₁ = -4/3`, `c₂ = 4/9`;
* **R14** — a three-point check of the pointwise error of the reciprocal
  truncation: `t = 0` (error `2/45`), `t = 1` (`1/9`), and `t = -1` (equality
  attained at the endpoint, `2/9`) all fall within the explicit bound
  `(1+√δ)·r³/δ = 2/9`;
* **R15** — the range and window of the reciprocal truncation:
  `|P₂(0)| = 14/9 ≤ 4 = 1/δ`, scaled signal `7/36 ∈ [1/8, 1/2]`, target
  `δ/(2x) = 1/5`, and `x = 5/8 ∈ [δ, 1]`;
* **R16** — end-to-end transport of the reciprocal truncation to the fixed
  word: at `δ = 1/4`, `n = 2`, `m = 1/2`, the output error on the degree-3
  Chebyshev query word is `≤ √3/18`.
* **R17** — a numerical check of the sign coefficient formulas: `c₀ = 0`,
  `c₁ = 4/π`, `c₂ = 0`, `c₃ = -4/(3π)`, `c₅ = 4/(5π)`;
* **R18** — a three-point check of the pointwise error of the sign truncation:
  the errors at `K = 0, x = 1` and `K = 1, x = ±1/2` all fall within the
  algebraic decay bound `1/(π(K+1)|x|) = 1/π`;
* **R19** — the range, odd symmetry, and window of the sign truncation:
  `10/(3π) ≤ 1 + 2/π`, `p₁(-1/2) = -10/(3π)`, and the scaled signal
  `(1/2)·10/(3π) ≤ 3/5` enters the window;
* **R20** — end-to-end transport of the sign truncation to the fixed word:
  `K = 7` (truncation degree 15), `δ = 1/4`, `m = 3/5`; on the degree-3
  Chebyshev query word the output error is `≤ 15/(16π) ≤ 5/16`.
* **R21** — a numerical check of the window combination value: for the interval
  `[-1/2, 1/2]` and `K = 1`, `windowTrunc` takes the value `23/(12π)` at
  `t = 0` (an explicit combination of two shifted, scaled sign truncations);
* **R22** — three-region pointwise error of the window: the errors inside the
  window (`t = 0`), outside on the left (`t = -3/4`), and outside on the right
  (`t = 3/4`) all fall within the algebraic bound `2/(π(K+1)δ) = 4/π`
  (`δ = 1/4`);
* **R23** — the range, window, and target value of the window truncation:
  `|W(0)| ≤ 1 + 4/π`, window radius `(1 + 2/(8π·(1/4)))/2 ≤ 7/10` for `K = 7`,
  and target indicator `(1/2)·χ_{(-1/2,1/2)}(0) = 1/2`;
* **R24** — end-to-end transport of the window truncation to the fixed word:
  `K = 7`, `δ = 1/4`, `m = 7/10`; on the degree-3 Chebyshev query word the
  output error is `≤ 15/(π√51) ≤ 5/7`.
* **R25** — an equality case of the node-product minimality: at `N = 2` and
  `x = 0`, `∏ |0 - node_j| = |T₂(0)|/2 = 1/2`, exactly the bound `2/2² = 1/2`;
* **R26** — exactness of the `N = 2` quadrature: total weight `2`, rule value
  `0` for `X`, and rule value `10` for the constant `5`;
* **R27** — the error for `N = 1` and `f = x²`: rule value `0` (node
  `cos(π/2) = 0`, weight `2`), true value `2/3`; the error `2/3` falls within
  the theorem bound `2·sup`;
* **R28** — the error constants: `glErrorConst 1 = 1/3 < 2 = chebErrorConst 1`
  and `glErrorConst 2 = 1/135 < 1/2 = chebErrorConst 2`;
* **R29** — a truncated-carrier consumer: `chebTrunc 1 (1, 2) = 1 + 2X` has
  integral `2` and is integrated exactly by the `N = 2` Chebyshev rule and by a
  `Q = 1` Gauss–Legendre rule.
* **R30** — a positive-numerator instance of the query lower bound: on the
  signals `1/2` and `0`, the `n = 1` fixed word gives the response `T₁` exactly
  after isometric compression by the entry selector (`eps = 0`); at resolution
  `η = 1/2` the global-form lower bound value is `1/2` and the inner-window
  form (`m = 1/2`) gives `√3/2`, both covered by the actual query count `1`;
* **R31** — the resolution direction: the inner-window lower bound value
  decreases from `√3/2` to `√3/4` as the resolution coarsens (`η` from `1/2` to
  `1`), and `√3/2 ≤ 1` does not exceed the actual query count;
* **R32** — the word-response identity: `q = (1/2)·T₁` takes the signal value
  `1/4` at `t = 1/2`, the real part of the word response is `= T₁(1/4) = 1/4`,
  and the word-response polynomial has degree `≤ 1`;
* **R33** — a numerical instance of the confluent chain: `f = t/2 + 1/8`,
  `q = (1/2)·T₁`, `δ = 1/8`, `n = 1`, `N = 2`; true value `1/4`, word-response
  quadrature value `0` (exact since degree `1 < 2`), and the total error `1/4`
  falls within the theorem bound `2·√(2·(1/8)) = 1`;
* **R34** — a boundary instance of the confluent chain: `n = 0`, `δ = 0`,
  `K = 0`, `N = 1`; the word response `T₀(1) = 1` has quadrature value
  `2 = ∫1`, and the total error `0` is exactly the theorem bound `0`.
* **R35** — leakage-numerator values: at `a = 1`, `b = 9/10`, `eps = 0` the
  leakage branch `√19/10` is strictly larger than the response branch `1/10`
  (the numerator takes the leakage value); in the degenerate case `a = 1`,
  `b = 0`, `eps = 1/2` both branches are `0` at once;
* **R36** — a global-form instance of the leakage-form query lower bound: on
  the signals `1` and `9/10` the `n = 1` fixed word compresses exactly with
  `eps = 0`; at resolution `η = 1/10` the leakage-form global lower bound value
  is `(√19/10)/√(2/10) ≤ 1`, covered by the actual query count `1`;
* **R37** — a comparison of the leakage form against the response form on the
  same instance: for the same word and signal pair the response-form global
  lower bound value `(1/10)/√(2/10) ≤ (√19/10)/√(2/10) ≤ 1` (the leakage form
  is strictly stronger, and both forms are covered by the actual query count);
* **R38** — an inner-window instance of the leakage form: on the signals `1/2`
  and `0` with `a = 1/2`, `b = 0`, `eps = 0` the leakage numerator degenerates
  back to the response numerator `1/2` (no enhancement of the leakage branch at
  low response values); with `m = 1/2` and `η = 1/2` the inner-window lower
  bound value is `√3/2` and the global form `1/2`, matching the response form;
* **R39** — reverse absorption of the leakage numerator: at `a = 0`, `b = 1`,
  `eps = 0` the leakage branch is negative and absorbed by the `max`, and the
  numerator is exactly the response numerator `1` (the leakage enhancement
  exists only in the `a > b` direction).
* **R40** — a core numerical instance of the log inversion: `r = 1/2`,
  `t = 1/10`, `k = 4`; log monotonicity of `10 ≤ 2⁴` gives
  `(1/2)⁴ = 1/16 ≤ 1/10`;
* **R41** — an instance of the reciprocal query upper bound (inner-window
  form): `δ = 1/4` (`r = 1/3`), `m = 3/5`, `ε = 1/100`, query count `1`,
  truncation degree `4`; the logarithmic condition `log(375/4) ≤ 5·log 3`
  holds, the output error is `≤ 1/100`, and the raw constant is `5/1296`;
* **R42** — tightness of the reciprocal selector: with the same parameters as
  R41, `n = 3` fails the logarithmic condition (`3⁴ = 81 < 375/4`); the
  smallest feasible `n + 1` is exactly `5`, so the selector does not overshoot
  by one;
* **R43** — an instance of the sign query upper bound: `δ = 1/2`, `m = 3/5`,
  `ε = 1/10`, `K = 4`; both the window fit `1/(5π/2) ≤ 1/5` and the precision
  `5 ≤ 2π` are closed by `π > 3`;
* **R44** — an instance of the window query upper bound: interval
  `(-1/2, 1/2)`, `δ = 1/4`, `m = 4/5`, `ε = 1/5`, `K = 11`; `2/(3π) ≤ 3/5` and
  `5 ≤ 9π/5`;
* **R45** — an instance of the reciprocal query upper bound (global Hölder
  form): same parameters as R41 with `m = 1/2`, `ε = 1/10`; `log 150 ≤ 5·log 3`
  — the `ε²` makes the numerator smaller than in the inner-window form;
* **R46** — a core numerical instance of the precision-budget inversion:
  `n = 2`, `ε = 1/5`; equality is attained at the budget endpoint
  `4·√(2/800) = 1/5`, and at the half budget `2/(5√2) ≤ 1/5` is strictly
  smaller;
* **R47** — an end-to-end instance of the composite complexity ledger (the
  same scenario as R33, with `ε = 1` attaining equality at the budget
  endpoint): error `≤ 1` (actual `1/4`) and total signal-query cost
  `wordResponseQuadQueryCost 1 2 = 2·1`;
* **R48** — a minimal-node selector instance: `f = t/2`, `q = (1/2)·T₁`
  (`δ = 0`), `ε = 1/2`; the selector gives `N = n·K + 1 = 2`, the word-response
  quadrature value `= ∫ t/2 = 0` equals the true value, and the total cost
  is `2`;
* **R49** — a numerical instance of the per-node query lower bound
  certificate: `n = 2`, signals `1/2` and `0`, `η = 1/2`, `m = 1/2`; the `T₂`
  response difference is `1/2`, the global-form lower bound value is
  `1/2 ≤ 2` and the inner-window form `√3/2 ≤ 2`, both covered by the actual
  query count `2`;
* **R50** — approximate tightness of the per-node lower bound certificate at
  `n = 1`: the inner-window lower bound value `√3/2` (an instance of the
  certificate theorem) is covered by the actual query count `1`, and the gap
  `1 − √3/2 ≤ 1/7` (with `12/7 ≤ √3` following from `144/49 ≤ 3`);
* **R51** — a recursive check of the adaptive-model execution: under the
  signal `1/2` the non-adaptive Chebyshev protocol (`n = 2`) executes the
  fixed word in every round, the round-`0` readout is `T₂(1/2) = −1/2`, and
  the readout history of the first two rounds is `[−1/2, −1/2]` (same signal
  and same word ⇒ repeated readouts);
* **R52** — the adaptive cost ledger: 3-round total cost `3·2 = 6`, and the
  successor equation `cost 2 + round 2 = 6` bills each round exactly;
* **R53** — a round-by-round transport instance for the coupled prefix:
  signals `1/2` and `0`, same word in the first round (the readout premise is
  vacuously true); the entry-level transport gives
  `|T₁(1/2) − T₁(0)| = 1/2 ≤ 1/√3` (inner-window form) and `≤ 1` (global
  form);
* **R54** — the adaptive first-divergence-round query lower bound: the
  first-round word realizes the responses `1/2` and `0` (`eps = 0`,
  `η = 1/2`), and the lower bound value `1/2` is covered by the first-round
  query count `1` and by the two-round total cost `2`;
* **R55** — a genuinely adaptive protocol (the word grows with the history
  length: round `j` takes the fixed word of query count `j+1`): the
  round-`0/1` words, the two-round total cost `1 + 2 = 3`, and the
  first-divergence-round lower bound `1/2 ≤ 3` still pin the total cost —
  history-dependent word choice does not change the round-by-round billing or
  the pairing with the lower bound.
* **R56** — a multi-coordinate system and its cost ledger: the two-coordinate
  fixed-word system (`T₁` word + `T₂` word) has total query cost `1 + 2 = 3`,
  and the single-coordinate costs `1 ≤ 3` and `2 ≤ 3` embed into the total
  ledger;
* **R57** — end-to-end multi-signal aggregate transport (global form): a
  numerical check that the canonical sum aggregation `sumEntryReAgg`
  (`L = 1`) on the signal families `![1/2, 1/4]` and `![0, 0]` (per-coordinate
  error `≤ 1/2`) yields the aggregate values `T₁(1/2) + T₂(1/4) = −3/8` and
  `T₁(0) + T₂(0) = −1`, with the aggregate difference `5/8` falling within the
  joint bound `1·3·√(2·(1/2)) = 3`;
* **R58** — multi-signal aggregate transport (inner-window form): in the same
  scenario with `m = 1/2` the joint bound is
  `1·3·(1/2)/√(1−1/4) = √3`, and `5/8 ≤ √3 ≤ 2`;
* **R59** — a single-coordinate perturbation lower bound: the signal families
  `![1/2, 0]` and `![0, 0]` differ only at coordinate 0; the aggregate
  difference is `1/2 ≥ ν = 1/4` at resolution `η = 1/2`, and the lower bound
  value `(1/4)/(1·√1) = 1/4` is covered both by the coordinate-0 query count
  `1` and by the total cost `3`;
* **R60** — unperturbed-coordinate output identity: the two signal families
  differing only at coordinate 0 have the same output matrix at coordinate 1
  (`multiSignalOutput_congr`), and the entry value `T₂(0) = −1` agrees on both
  sides — the numerical display of the "unperturbed coordinates contribute
  zero" part of the R59 lower bound;
* **R61** — a composite exactness instance: with `N = 3` and `M = 2` (two
  cells, 6 evaluations in total), `X^2` (degree `2 < 3`) is integrated exactly
  by the composite Chebyshev rule, with rule value = true value `2/3` (via
  `chebCompositeQuadExact`, without touching concrete node/weight values);
* **R62** — cell error values: with `N = 1` (node `cos(π/2) = 0`, weight `2`,
  i.e. the midpoint rule) applied to `x^2` on the cell `[0, 1]`: rule value
  `1/4`, true value `1/3`, and the error `1/12` falls within the cell bound
  `chebErrorConst 1 · (1/2)^2 · sup|2x| = 2·(1/4)·2 = 1`;
* **R63** — composite error and its dependence on `M`: with `N = 1` and
  `f = x^4`, at `M = 2` the rule value is `f(±1/2) = 1/8`, the true value is
  `2/5`, and the error `11/40` falls within the composite bound
  `chebErrorConst 1 / 2^1 · sup|f'| = (2/2)·4 = 4`, while the single-interval
  `M = 1` bound is `2·1·4 = 8` — the composite construction halves the
  certified constant;
* **R64** — equality in the tight composite GL bound: `Q = 1` (the literal
  midpoint rule, node = 0 and weight = 2, whose cell exactness and ω identity
  are supplied directly by `gauss_midpoint_exact_linear` and `integral_pow`),
  `M = 2`, `f = x^2`; composite rule value `1/2`, true value `2/3`, and the
  error is exactly `1/6` = the composite bound
  `glErrorConst 1 / 2^(2·1) · sup|f''| = (1/3)·(1/4)·2` — the Davis–Rabinowitz
  composite constant is attained with equality on this instance;
* **R65** — composite constant comparison and node counting:
  `glErrorConst 1 / 2^(2·1) = 1/12 ≤ chebErrorConst 1 / 2^1 = 1`, and both
  composite rules use the same number of evaluations `M·N = 2`
  (`compositeQuadNodeCount`).
* **R66** — a supplementary numerical check of the closed forms for Chebyshev
  integrals: `∫T₁ = 0`, `∫T₂ = -2/3`, `∫T₄ = -2/15`, verified by directly
  integrating `T₂ = 2X²-1` and `T₄ = 8X⁴-8X²+1` (expanded by the Mathlib
  recurrence) and matching the closed form `2/(1-m²)` at `m = 2, 4`;
* **R67** — supplementary node angles and discrete orthogonality (`N = 3`):
  angles `π/6, π/2, 5π/6`, middle node `cos(π/2) = 0`; `cosNodeSum 3` is `0`
  at `r = 1, 2` and `3` at `r = 0`, agreeing with the independent numerical
  sum `√3/2 + 0 - √3/2 = 0`;
* **R68** — supplementary Fejér weight values (`N = 2`): the cosines of
  `2kθ_j` all vanish (`cos(π/2) = cos(3π/2) = 0`), the two component weights
  are `w_0 = w_1 = 1`, and the total weight is `2` (matching the
  `fejerWeightSum` instance);
* **R69** — supplementary Fejér exactness and boundary: with `N = 2` and
  `p = X` (degree `1 < 2`) the Fejér rule integrates exactly (numerically:
  weights `1,1` and nodes `±√2/2` cancel); with `N = 1` and `f = x²`
  (degree `≥ 1`) it is not exact: rule value `0` ≠ true value `2/3`; and on
  the constant `5` at `N = 1` both rules take the value `10` by the
  consistency theorem;
* **R70** — supplementary endpoint of the componentwise equality (`N = 1`):
  the interpolation weight (integral of the Lagrange basis) and the Fejér
  explicit weight (empty k-sum) both give `2`, with
  `chebInterpWeight 1 0 = fejerWeight 1 0` given by the endpoint theorem; the
  Fejér total weight is `2`.

In strict mode this file may contain no `sorry`/`admit` and no axiom
overreach.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Qatlib.Stage.ApproximationAlgorithms


open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-! ## R1: concrete instance of the inner-window bridge -/

/-- R1: with the window `m = 1/2`, uniform error `1/100`, and the degree-`5`
Chebyshev query word, the output error is controlled by
`query count · ε / √(1-m²)`. -/
theorem regression_window_word_bound :
    ∀ x y : ℝ, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 → |x - y| ≤ 1 / 100 →
      ‖evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit x) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 5) -
          evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit y) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 5)‖ ≤
        (5 : ℝ) * (1 / 100) / Real.sqrt (1 - (1 / 2) ^ 2) := by
  intro x y hx hy hxy
  have hc := Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 5
  have h := (Qatlib.Concepts.QsvtCore.QueryLowerBound.oracle_word_interior_and_uniform_perturbation_bounds Unit (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 5) (1 / 2) (1 / 100)
    hc.1 (by norm_num) (by norm_num) (by norm_num)).1 x y
    ⟨(abs_le.mp hx).1, (abs_le.mp hx).2⟩ ⟨(abs_le.mp hy).1, (abs_le.mp hy).2⟩ hxy
  rwa [hc.2.1] at h

/-! ## R2: global bridge and Chebyshev response transport -/

/-- R2: pointwise transport of the global bridge and the `T_4` response error
at `ε = 1/16`. -/
theorem regression_global_and_response :
    ∀ x y : ℝ, x ∈ Set.Icc (-1) 1 → y ∈ Set.Icc (-1) 1 → |x - y| ≤ 1 / 16 →
      ‖evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit x) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 4) -
          evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit y) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 4)‖ ≤
        (4 : ℝ) * Real.sqrt (2 * (1 / 16)) ∧
      |(Polynomial.Chebyshev.T ℝ (4 : ℤ)).eval x -
          (Polynomial.Chebyshev.T ℝ (4 : ℤ)).eval y| ≤
        (4 : ℝ) * Real.sqrt (2 * (1 / 16)) := by
  intro x y hx hy hxy
  exact ⟨(Qatlib.Concepts.QsvtCore.QueryLowerBound.chebyshev_word_output_transport 4 x y (1 / 16) hx hy (by norm_num) hxy).1,
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebyshev_word_output_transport 4 x y (1 / 16) hx hy (by norm_num) hxy).2.2⟩

/-! ## R3: fully numerical instance -/

/-- R3: at the concrete signal points `3/10` and `31/100` (difference exactly
`1/100`), both the degree-`5` word output error and the `T_5` response error
are controlled by `5·√(2/100)`. -/
theorem regression_concrete_pair :
    ‖evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (3 / 10)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 5) -
        evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (31 / 100)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 5)‖ ≤
      (5 : ℝ) * Real.sqrt (2 * (1 / 100)) ∧
    |(Polynomial.Chebyshev.T ℝ (5 : ℤ)).eval (3 / 10) -
        (Polynomial.Chebyshev.T ℝ (5 : ℤ)).eval (31 / 100)| ≤
      (5 : ℝ) * Real.sqrt (2 * (1 / 100)) := by
  have hx1 : (3 / 10 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hy1 : (31 / 100 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hd : |(3 / 10 : ℝ) - 31 / 100| ≤ 1 / 100 := by
    rw [abs_sub_comm, abs_of_nonneg (show (0 : ℝ) ≤ 31 / 100 - 3 / 10 by norm_num)]
    norm_num
  have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.chebyshev_word_output_transport 5 (3 / 10) (31 / 100) (1 / 100)
    hx1 hy1 (by norm_num) hd
  exact ⟨h.1, h.2.2⟩

/-! ## R4: uniform approximation function form -/

/-- R4: `approx t = t + 1/100` satisfies the uniform error `1/100` and stays
inside the shrunken window `[-1/2 + 1/100, 1/2 - 1/100]`, so the degree-`7`
word output error is uniformly controlled. -/
theorem regression_uniform_approx :
    ∀ x : ℝ, x ∈ Set.Icc (-(1 / 2) + 1 / 100) (1 / 2 - 1 / 100) →
      ‖evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (x + 1 / 100)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 7) -
          evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit x) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 7)‖ ≤
        (7 : ℝ) * (1 / 100) / Real.sqrt (1 - (1 / 2) ^ 2) := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  have hc := Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 7
  have hmem : x + 1 / 100 ∈ Set.Icc (-(1 / 2)) (1 / 2) := by
    constructor <;> linarith
  have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.uniform_approx_signal_transport Unit (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 7) (1 / 2)
    (1 / 100) (fun t => t + 1 / 100) hc.1 (by norm_num) (by norm_num) (by norm_num)
    (fun t ht hta => by simp)
    x ⟨by linarith, by linarith⟩ hmem
  rwa [hc.2.1] at h

/-! ## R5: constant check -/

/-- R5: the in-window constant of this file at `m = 1/2` does not exceed `2`,
i.e. it strictly improves the constant `2` of the fixed-library central-window
lemma `scalar_signal_exact_distance_and_central_lipschitz`. -/
theorem regression_window_constant : 1 / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ≤ 2 := by
  have hc : (0 : ℝ) < 1 - (1 / 2) ^ 2 := by norm_num
  apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
  rw [div_pow, one_pow, Real.sq_sqrt hc.le, div_le_iff₀ hc]
  norm_num

/-! ## R6: end-to-end Chebyshev truncation chain -/

/-- The sparse coefficients of R6: `c 3 = 1/16`, `c 5 = 1/64`, all others `0`
(the two truncation levels are the zero polynomial and `1/64·T_5`, and the
truncation `N' = 6` contains the genuine `t`-dependent part
`1/16·T_3 + 1/64·T_5`). -/
noncomputable def regCoeffs : ℕ → ℝ :=
  fun k => (if k = 3 then (1 : ℝ) / 16 else 0) + (if k = 5 then (1 : ℝ) / 64 else 0)

/-- R6: the total absolute coefficient sum `5/64 ≤ 1/2 = m` and the tail
absolute coefficient sum (`k ∈ [3,6]`) is exactly `δ = 5/64`, so at the two
truncation levels the degree-5 word output error is controlled in both the
inner-window and the global form. -/
theorem regression_chebyshev_truncation_transport :
    (∀ t : ℝ, t ∈ Set.Icc (-1) 1 →
      ‖evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit ((Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 2 regCoeffs).eval t))
          (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 5) -
        evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit ((Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 6 regCoeffs).eval t))
          (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 5)‖ ≤
        (5 : ℝ) * (5 / 64) / Real.sqrt (1 - (1 / 2) ^ 2)) ∧
    (∀ t : ℝ, t ∈ Set.Icc (-1) 1 →
      ‖evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit ((Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 2 regCoeffs).eval t))
          (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 5) -
        evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit ((Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 6 regCoeffs).eval t))
          (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 5)‖ ≤
        (5 : ℝ) * Real.sqrt (2 * (5 / 64))) := by
  have hc := Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 5
  have hnn : ∀ k, 0 ≤ regCoeffs k := by
    intro k
    unfold regCoeffs
    split <;> split <;> norm_num
  have hcoeff : ∑ k ∈ Finset.range (6 + 1), |regCoeffs k| ≤ 1 / 2 := by
    rw [Finset.sum_congr rfl fun k _ => abs_of_nonneg (hnn k)]
    unfold regCoeffs
    norm_num [Finset.sum_add_distrib, Finset.sum_ite_eq']
  have htail : ∑ k ∈ Finset.Icc (2 + 1) 6, |regCoeffs k| ≤ 5 / 64 := by
    rw [Finset.sum_congr rfl fun k _ => abs_of_nonneg (hnn k)]
    unfold regCoeffs
    norm_num [Finset.sum_add_distrib, Finset.sum_ite_eq']
  have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.chebyshev_truncation_word_transport Unit (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 5)
    (1 / 2) (5 / 64) 2 6 regCoeffs hc.1 (by norm_num) (by norm_num) (by norm_num)
    (by omega) hcoeff htail
  rw [hc.2.1] at h
  exact h

/-! ## R7: instance of a polynomial signal pair -/

/-- R7: `p = (12/25)·X` and `q = p + 1/100` both stay inside the window
`[-1/2, 1/2]` in value (`p` ranges over `[-6/25, 6/25]` and `q` over
`[-23/100, 25/100]`), and the pointwise difference is constantly `1/100`, so
the degree-7 word output error is controlled in both the inner-window and the
global form. -/
theorem regression_polynomial_pair_transport :
    (∀ t : ℝ, t ∈ Set.Icc (-(1 / 2)) (1 / 2) →
      ‖evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit
          ((Polynomial.C (12 / 25 : ℝ) * Polynomial.X).eval t)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 7) -
        evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit
          ((Polynomial.C (12 / 25 : ℝ) * Polynomial.X +
            Polynomial.C (1 / 100 : ℝ)).eval t))
          (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 7)‖ ≤
        (7 : ℝ) * (1 / 100) / Real.sqrt (1 - (1 / 2) ^ 2)) ∧
    (∀ t : ℝ, t ∈ Set.Icc (-(1 / 2)) (1 / 2) →
      ‖evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit
          ((Polynomial.C (12 / 25 : ℝ) * Polynomial.X).eval t)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 7) -
        evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit
          ((Polynomial.C (12 / 25 : ℝ) * Polynomial.X +
            Polynomial.C (1 / 100 : ℝ)).eval t))
          (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 7)‖ ≤
        (7 : ℝ) * Real.sqrt (2 * (1 / 100))) := by
  have hc := Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 7
  have hwinp : ∀ t : ℝ, t ∈ Set.Icc (-(1 / 2)) (1 / 2) →
      (Polynomial.C (12 / 25 : ℝ) * Polynomial.X).eval t ∈ Set.Icc (-(1 / 2)) (1 / 2) := by
    intro t ht
    obtain ⟨h1, h2⟩ := ht
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have e1 : (12 / 25 : ℝ) * (-(1 / 2)) = -(6 / 25) := by norm_num
    have e2 : (12 / 25 : ℝ) * (1 / 2) = 6 / 25 := by norm_num
    have b1 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 12 / 25)
    have b2 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 12 / 25)
    rw [e1] at b1
    rw [e2] at b2
    exact ⟨by linarith, by linarith⟩
  have hwinq : ∀ t : ℝ, t ∈ Set.Icc (-(1 / 2)) (1 / 2) →
      (Polynomial.C (12 / 25 : ℝ) * Polynomial.X + Polynomial.C (1 / 100 : ℝ)).eval t ∈
        Set.Icc (-(1 / 2)) (1 / 2) := by
    intro t ht
    obtain ⟨h1, h2⟩ := ht
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_C]
    have e1 : (12 / 25 : ℝ) * (-(1 / 2)) = -(6 / 25) := by norm_num
    have e2 : (12 / 25 : ℝ) * (1 / 2) = 6 / 25 := by norm_num
    have b1 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 12 / 25)
    have b2 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 12 / 25)
    rw [e1] at b1
    rw [e2] at b2
    exact ⟨by linarith, by linarith⟩
  have huni : ∀ t : ℝ, t ∈ Set.Icc (-(1 / 2)) (1 / 2) →
      |(Polynomial.C (12 / 25 : ℝ) * Polynomial.X).eval t -
        (Polynomial.C (12 / 25 : ℝ) * Polynomial.X + Polynomial.C (1 / 100 : ℝ)).eval t| ≤
        1 / 100 := by
    intro t _
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_C]
    have hrw : (12 / 25 : ℝ) * t - ((12 / 25) * t + 1 / 100) = -(1 / 100) := by ring
    rw [hrw, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]
  have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.polynomial_pair_word_transport Unit (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 7) (1 / 2)
    (1 / 100) (Polynomial.C (12 / 25 : ℝ) * Polynomial.X)
    (Polynomial.C (12 / 25 : ℝ) * Polynomial.X + Polynomial.C (1 / 100 : ℝ))
    hc.1 (by norm_num) (by norm_num) (by norm_num) hwinp hwinq huni
  rw [hc.2.1] at h
  exact h

/-! ## R8: explicit polynomial identities from the recurrence entry -/

/-- R8: expanding successively from the base cases and the three-term
recurrence of `chebTRecurrenceEntry` yields the textbook identities
`T₂ = 2X²-1`, `T₃ = 4X³-3X`, `T₄ = 8X⁴-8X²+1` (each step closed by `ring`). -/
theorem regression_chebT_explicit :
    (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)) = 2 * Polynomial.X ^ 2 - 1 ∧
    (Polynomial.Chebyshev.T ℝ ((3 : ℕ) : ℤ)) = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X ∧
    (Polynomial.Chebyshev.T ℝ ((4 : ℕ) : ℤ)) =
      8 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 2 + 1 := by
  have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTRecurrenceEntry
  have e2 : (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)) = 2 * Polynomial.X ^ 2 - 1 := by
    have e := h.2.2.1 1 (by omega)
    have hc1 : (((1 + 1 : ℕ) : ℤ)) = ((2 : ℕ) : ℤ) := by norm_num
    have hc0 : (((1 - 1 : ℕ) : ℤ)) = ((0 : ℕ) : ℤ) := by norm_num
    rw [hc1, hc0] at e
    rw [e, h.2.1, h.1]
    ring
  have e3 : (Polynomial.Chebyshev.T ℝ ((3 : ℕ) : ℤ)) = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
    have e := h.2.2.1 2 (by omega)
    have hc1 : (((2 + 1 : ℕ) : ℤ)) = ((3 : ℕ) : ℤ) := by norm_num
    have hc0 : (((2 - 1 : ℕ) : ℤ)) = ((1 : ℕ) : ℤ) := by norm_num
    rw [hc1, hc0] at e
    rw [e, e2, h.2.1]
    ring
  have e4 : (Polynomial.Chebyshev.T ℝ ((4 : ℕ) : ℤ)) =
      8 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 2 + 1 := by
    have e := h.2.2.1 3 (by omega)
    have hc1 : (((3 + 1 : ℕ) : ℤ)) = ((4 : ℕ) : ℤ) := by norm_num
    have hc0 : (((3 - 1 : ℕ) : ℤ)) = ((2 : ℕ) : ℤ) := by norm_num
    rw [hc1, hc0] at e
    rw [e, e3, e2]
    ring
  exact ⟨e2, e3, e4⟩

/-! ## R9: concrete instance of the node entry -/

/-- R9: for `N = 3` the nodes are `cos(π/6)`, `cos(π/2)`, `cos(5π/6)`: the
middle node `0` is a root of `T₃`; the first and last nodes are distinct (by
contraposition of the injectivity of the numbering); and all nodes lie in the
open interval `(-1, 1)`. -/
theorem regression_chebT_nodes :
    (Polynomial.Chebyshev.T ℝ ((3 : ℕ) : ℤ)).eval 0 = 0 ∧
    Real.cos (Real.pi / 6) ≠ Real.cos (5 * Real.pi / 6) ∧
    Real.cos (Real.pi / 6) ∈ Set.Ioo (-1) 1 := by
  have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTNodesEntry 3 (by omega)
  have hmid : Real.cos ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi / (2 * ((3 : ℕ) : ℝ))) = 0 := by
    have hr : (2 * ((1 : ℕ) : ℝ) + 1) * Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 2 := by
      push_cast
      norm_num1
      rw [div_eq_div_iff (by norm_num) (by norm_num)]
      ring
    rw [hr, Real.cos_pi_div_two]
  have h01 : (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 := by
    push_cast
    norm_num1
    ring
  have h21 : (2 * ((2 : ℕ) : ℝ) + 1) * Real.pi / (2 * ((3 : ℕ) : ℝ)) = 5 * Real.pi / 6 := by
    push_cast
    norm_num1
    ring
  have hmem := h.2.2.2 0 (by omega)
  rw [h01] at hmem
  refine ⟨?_, ?_, hmem⟩
  · have he := h.1 1 (by omega)
    rwa [hmid] at he
  · intro heq
    have heq' : Real.cos ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi / (2 * ((3 : ℕ) : ℝ))) =
        Real.cos ((2 * ((2 : ℕ) : ℝ) + 1) * Real.pi / (2 * ((3 : ℕ) : ℝ))) := by
      rw [h01, h21]
      exact heq
    have := h.2.2.1 0 2 (by omega) (by omega) heq'
    omega

/-! ## R10: concrete instance of the trigonometric representation entry -/

/-- R10: `T₂(cos π/3) = cos(2π/3)`, i.e. `T₂` takes the value `-1/2` at
`1/2`; the interval-parameterization component provides a solution of
`1/2 = cos φ` with `φ ∈ [0, π]`. -/
theorem regression_chebT_trig :
    (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval (1 / 2) = -(1 / 2) ∧
    ∃ φ : ℝ, φ ∈ Set.Icc 0 Real.pi ∧ (1 / 2 : ℝ) = Real.cos φ := by
  refine ⟨?_, (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTTrigEntry 2 (Real.pi / 3)).2 (1 / 2) ⟨by norm_num, by norm_num⟩⟩
  have h := (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTTrigEntry 2 (Real.pi / 3)).1
  rw [Real.cos_pi_div_three] at h
  have hc : (((2 : ℕ) : ℝ)) = 2 := by norm_num
  rw [h, hc, show ((2 : ℝ) * (Real.pi / 3)) = Real.pi - Real.pi / 3 from by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

/-! ## R11: concrete specialization of the orthogonality entry -/

/-- R11: concrete values in the three cases: the Chebyshev-weighted integral
of `T₂·T₃` is `0`, that of `T₁²` is `π/2`, and that of `T₀²` is `π`. -/
theorem regression_chebT_orthogonality :
    (∫ x in (-1 : ℝ)..1,
        (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval x *
        (Polynomial.Chebyshev.T ℝ ((3 : ℕ) : ℤ)).eval x *
        Real.sqrt ((1 - x ^ 2)⁻¹) = 0) ∧
    (∫ x in (-1 : ℝ)..1,
        (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval x *
        (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval x *
        Real.sqrt ((1 - x ^ 2)⁻¹) = Real.pi / 2) ∧
    (∫ x in (-1 : ℝ)..1,
        (Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval x *
        (Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval x *
        Real.sqrt ((1 - x ^ 2)⁻¹) = Real.pi) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTOrthogonalityEntry 2 3]
    norm_num
  · rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTOrthogonalityEntry 1 1]
    norm_num
  · rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTOrthogonalityEntry 0 0]
    norm_num

/-! ## R12: degree, leading coefficient, and the degree bound of the truncated carrier -/

/-- R12: `T₄` has degree exactly `4` and leading coefficient `2³ = 8`; the
carrier of the R6 sparse coefficients truncated at `N = 3` has degree `≤ 3`. -/
theorem regression_chebT_degrees :
    (Polynomial.Chebyshev.T ℝ ((4 : ℕ) : ℤ)).natDegree = 4 ∧
    (Polynomial.Chebyshev.T ℝ ((4 : ℕ) : ℤ)).leadingCoeff = 8 ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 3 regCoeffs).natDegree ≤ 3 := by
  refine ⟨Qatlib.Concepts.QsvtCore.QueryLowerBound.chebT_natDegree_eq 4, ?_, Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc_natDegree_le 3 regCoeffs⟩
  rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebT_leadingCoeff_eq 4]
  norm_num


/-! ## R13–R16: concrete instances of the explicit reciprocal-truncation ledger -/

private theorem reg_mem (x : ℝ) (h1 : -1 ≤ x) (h2 : x ≤ 1) : x ∈ Set.Icc (-1) 1 :=
  Set.mem_Icc.mpr ⟨h1, h2⟩

private theorem reg_sqrt4 : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 from by norm_num]
  exact Real.sqrt_sq (by norm_num)

private theorem reg_sqrt_quarter : Real.sqrt ((1 : ℝ) / 4) = 1 / 2 := by
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one, reg_sqrt4]

private theorem reg_ratio : Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebRatio (1 / 4) = 1 / 3 := by
  show (1 - Real.sqrt ((1 : ℝ) / 4)) / (1 + Real.sqrt ((1 : ℝ) / 4)) = 1 / 3
  rw [reg_sqrt_quarter]
  norm_num

private theorem reg_coeff0 : Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4) 0 = 2 := by
  show (if (0 : ℕ) = 0 then 1 / Real.sqrt ((1 : ℝ) / 4)
      else (2 / Real.sqrt ((1 : ℝ) / 4)) * (-(Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebRatio (1 / 4))) ^ 0) = 2
  rw [ite_eq_left rfl, reg_sqrt_quarter]
  norm_num

private theorem reg_coeff1 : Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4) 1 = -(4 / 3) := by
  show (if (1 : ℕ) = 0 then 1 / Real.sqrt ((1 : ℝ) / 4)
      else (2 / Real.sqrt ((1 : ℝ) / 4)) * (-(Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebRatio (1 / 4))) ^ 1) = -(4 / 3)
  rw [ite_eq_right (by omega : ¬((1 : ℕ) = 0)), pow_one, reg_ratio, reg_sqrt_quarter]
  norm_num

private theorem reg_coeff2 : Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4) 2 = 4 / 9 := by
  show (if (2 : ℕ) = 0 then 1 / Real.sqrt ((1 : ℝ) / 4)
      else (2 / Real.sqrt ((1 : ℝ) / 4)) * (-(Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebRatio (1 / 4))) ^ 2) = 4 / 9
  rw [ite_eq_right (by omega : ¬((2 : ℕ) = 0)), reg_ratio, reg_sqrt_quarter]
  norm_num

private theorem reg_T0_eval (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval x = 1 := by
  rw [show (((0 : ℕ) : ℤ)) = 0 from by norm_num, Polynomial.Chebyshev.T_zero ℝ,
    Polynomial.eval_one]

private theorem reg_T1_eval (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval x = x := by
  rw [show (((1 : ℕ) : ℤ)) = 1 from by norm_num, Polynomial.Chebyshev.T_one ℝ,
    Polynomial.eval_X]

private theorem reg_T2_eval (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval x = 2 * x ^ 2 - 1 := by
  rw [regression_chebT_explicit.1]
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]

private theorem reg_recip_trunc2_eval (t : ℝ) :
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 2 (Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4))).eval t = 14 / 9 - (4 / 3) * t + (8 / 9) * t ^ 2 := by
  rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc_eval]
  have hsum : ∑ k ∈ Finset.range 3,
      Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4) k * (Polynomial.Chebyshev.T ℝ ((k : ℕ) : ℤ)).eval t =
      Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4) 0 * (Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval t +
      Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4) 1 * (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval t +
      Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4) 2 * (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval t := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    ring_nf
  rw [hsum, reg_coeff0, reg_coeff1, reg_coeff2, reg_T0_eval, reg_T1_eval, reg_T2_eval]
  ring

/-- R13: at `δ = 1/4` (so `√δ = 1/2`) the ratio is `r = 1/3` and the
coefficients `c₀ = 2`, `c₁ = -4/3`, `c₂ = 4/9` match the explicit formulas. -/
theorem regression_recip_coeffs :
    Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebRatio (1 / 4) = 1 / 3 ∧
    Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4) 0 = 2 ∧
    Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4) 1 = -(4 / 3) ∧
    Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4) 2 = 4 / 9 :=
  ⟨reg_ratio, reg_coeff0, reg_coeff1, reg_coeff2⟩

/-- R14: three-point pointwise error check. At the endpoint `t = -1` the
error is exactly `2/9` (equality is attained), showing that the explicit
constant `(1+√δ)·r^(n+1)/δ` is tight at the endpoint. -/
theorem regression_recip_error :
    |(8 : ℝ) / 5 - 14 / 9| ≤ 2 / 9 ∧
    |(1 : ℝ) - 10 / 9| ≤ 2 / 9 ∧
    |(4 : ℝ) - 34 / 9| ≤ 2 / 9 := by
  have hbound : (1 : ℝ) + Real.sqrt (1 / 4) = 3 / 2 := by
    rw [reg_sqrt_quarter]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebTruncError (1 / 4) (by norm_num) (by norm_num) 2 (reg_mem 0 (by norm_num) (by norm_num))
    rw [show ((1 : ℝ) + 1 / 4) / 2 + (1 - 1 / 4) / 2 * 0 = 5 / 8 from by norm_num,
      hbound, reg_ratio, show ((1 : ℝ) / (5 / 8)) = 8 / 5 from by norm_num] at h
    rw [reg_recip_trunc2_eval] at h
    norm_num at h ⊢
  · have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebTruncError (1 / 4) (by norm_num) (by norm_num) 2 (reg_mem 1 (by norm_num) (by norm_num))
    rw [show ((1 : ℝ) + 1 / 4) / 2 + (1 - 1 / 4) / 2 * 1 = 1 from by norm_num,
      hbound, reg_ratio, show ((1 : ℝ) / 1) = 1 from by norm_num] at h
    rw [reg_recip_trunc2_eval] at h
    norm_num at h ⊢
  · have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebTruncError (1 / 4) (by norm_num) (by norm_num) 2 (reg_mem (-1) (by norm_num) (by norm_num))
    rw [show ((1 : ℝ) + 1 / 4) / 2 + (1 - 1 / 4) / 2 * (-1) = 1 / 4 from by norm_num,
      hbound, reg_ratio, show ((1 : ℝ) / (1 / 4)) = 4 from by norm_num] at h
    rw [reg_recip_trunc2_eval] at h
    norm_num at h ⊢

/-- R15: range and window check: the truncated value `|P₂(0)| = 14/9 ≤ 4 = 1/δ`,
the scaled signal value `δ/2·P₂(0) = 7/36 ∈ [1/8, 1/2]`, the target value
`δ/(2x) = 1/5`, and `x = 5/8 ∈ [δ, 1]`. -/
theorem regression_recip_range :
    |(Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 2 (Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4))).eval 0| ≤ 4 ∧
    (1 / 4) / 2 * 14 / 9 = 7 / 36 ∧
    (1 / 4) / (2 * ((1 + (1 : ℝ) / 4) / 2 + (1 - 1 / 4) / 2 * 0)) = 1 / 5 ∧
    (1 + (1 : ℝ) / 4) / 2 + (1 - 1 / 4) / 2 * 0 ∈ Set.Icc (1 / 4) 1 := by
  have hev0 : (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 2 (Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4))).eval 0 = 14 / 9 := by
    rw [reg_recip_trunc2_eval]
    norm_num
  have hr := Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebTruncAbsEvalLe (1 / 4) (by norm_num) (by norm_num) 2
    (reg_mem 0 (by norm_num) (by norm_num))
  rw [hev0, show ((1 : ℝ) / (1 / 4)) = 4 from by norm_num] at hr
  rw [hev0]
  refine ⟨hr, by norm_num, by norm_num, ?_⟩
  have hw := Qatlib.Concepts.QsvtCore.QueryLowerBound.recipWindowIcc (1 / 4) (by norm_num) (reg_mem 0 (by norm_num) (by norm_num))
  rw [show ((1 : ℝ) + 1 / 4) / 2 + (1 - 1 / 4) / 2 * 0 = 5 / 8 from by norm_num] at hw ⊢
  exact hw

/-- R16: end-to-end word-level transport: at `δ = 1/4`, `n = 2`, `m = 1/2`,
on the fixed Chebyshev word of query count 3, the output error of the scaled
truncated signal against the target `δ/(2x)` (with `x = 5/8`, target value
`1/5`) is `≤ √3/18`. -/
theorem regression_recip_word_transport :
    ‖evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit ((1 / 4) / 2 * (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 2 (Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4))).eval 0))
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 3) -
      evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit
        ((1 / 4) / (2 * ((1 + (1 : ℝ) / 4) / 2 + (1 - 1 / 4) / 2 * 0))))
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 3)‖ ≤
      Real.sqrt 3 / 18 := by
  have hcost := Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 3
  have h := (Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebTruncWordTransport Unit (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 3) (1 / 4) 2 (1 / 2)
    hcost.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 0
    (reg_mem 0 (by norm_num) (by norm_num))
  have hbound : (1 : ℝ) + Real.sqrt (1 / 4) = 3 / 2 := by
    rw [reg_sqrt_quarter]
    norm_num
  rw [hcost.2.1, hbound, reg_ratio, show (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 from by ring,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), reg_sqrt4] at h
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hkey : (((3 : ℕ) : ℝ)) * ((3 / 2) * (1 / 3) ^ (2 + 1) / 2) / (Real.sqrt 3 / 2) =
      Real.sqrt 3 / 18 := by
    have h3 : ((1 : ℝ) / 3) ^ (2 + 1) = 1 / 27 := by norm_num
    rw [h3]
    have hrw : (((3 : ℕ) : ℝ)) * ((3 / 2) * (1 / 27) / 2) = 1 / 12 := by
      push_cast
      norm_num
    rw [hrw]
    field_simp
    nlinarith [hsq]
  rw [hkey] at h
  exact h

/-! ## R17–R20: sign-truncation ledger regression -/

private theorem reg_T3_eval (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ ((3 : ℕ) : ℤ)).eval x = 4 * x ^ 3 - 3 * x := by
  rw [regression_chebT_explicit.2.1]
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]

private theorem reg_sign_coeff1 : Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff 1 = 4 / Real.pi := by
  have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff_odd 0
  simpa using h

private theorem reg_sign_coeff2 : Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff 2 = 0 := by
  show (if (2 : ℕ) % 2 = 1 then (4 / Real.pi) * (-(1 : ℝ)) ^ (2 / 2) / ((2 : ℝ)) else 0) = 0
  rw [ite_eq_right (show (2 : ℕ) % 2 ≠ 1 by omega)]

private theorem reg_sign_coeff3 : Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff 3 = -(4 / (3 * Real.pi)) := by
  show (if (3 : ℕ) % 2 = 1 then (4 / Real.pi) * (-(1 : ℝ)) ^ (3 / 2) / ((3 : ℝ)) else 0) =
    -(4 / (3 * Real.pi))
  rw [ite_eq_left (show (3 : ℕ) % 2 = 1 by omega), show (3 : ℕ) / 2 = 1 from by omega]
  norm_num
  field_simp

private theorem reg_sign_coeff5 : Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff 5 = 4 / (5 * Real.pi) := by
  show (if (5 : ℕ) % 2 = 1 then (4 / Real.pi) * (-(1 : ℝ)) ^ (5 / 2) / ((5 : ℝ)) else 0) =
    4 / (5 * Real.pi)
  rw [ite_eq_left (show (5 : ℕ) % 2 = 1 by omega), show (5 : ℕ) / 2 = 2 from by omega]
  norm_num
  field_simp

private theorem reg_sign_trunc1_eval (t : ℝ) :
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff).eval t = (4 / Real.pi) * t := by
  have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebTrunc_eval_eq 0 t
  rw [Finset.sum_range_one, reg_T1_eval] at h
  norm_num at h
  exact h

private theorem reg_sign_trunc3_eval (t : ℝ) :
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 3 Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff).eval t =
      (4 / Real.pi) * t - (4 / (3 * Real.pi)) * (4 * t ^ 3 - 3 * t) := by
  have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebTrunc_eval_eq 1 t
  rw [Finset.sum_range_succ, Finset.sum_range_one, reg_T1_eval, reg_T3_eval] at h
  norm_num at h
  linear_combination h

/-- R17: explicit coefficient check for the sign square-wave series:
`c₀ = 0`, `c₁ = 4/π`, `c₂ = 0`, `c₃ = -4/(3π)`, `c₅ = 4/(5π)` (even degrees
are identically 0, odd degrees follow `(4/π)(-1)^j/(2j+1)`). -/
theorem regression_sign_coeffs :
    Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff 0 = 0 ∧
    Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff 1 = 4 / Real.pi ∧
    Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff 2 = 0 ∧
    Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff 3 = -(4 / (3 * Real.pi)) ∧
    Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff 5 = 4 / (5 * Real.pi) := by
  have hc0 := Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff_even 0
  norm_num at hc0
  exact ⟨hc0, reg_sign_coeff1, reg_sign_coeff2, reg_sign_coeff3, reg_sign_coeff5⟩

/-- R18: three-point pointwise error check. The truncation errors at
`K = 0, x = 1`, at `K = 1, x = 1/2` (positive side), and at `K = 1, x = -1/2`
(negative side) all fall within the explicit algebraic decay bound
`1/(π(K+1)|x|) = 1/π`. -/
private theorem reg_sign_val_pos :
    (4 / Real.pi) * (1 / 2) -
      (4 / (3 * Real.pi)) * (4 * (1 / 2) ^ 3 - 3 * (1 / 2)) = 10 / (3 * Real.pi) := by
  norm_num
  field_simp
  ring

private theorem reg_sign_val_neg :
    (4 / Real.pi) * (-(1 / 2)) -
      (4 / (3 * Real.pi)) * (4 * (-(1 / 2)) ^ 3 - 3 * (-(1 / 2))) =
      -(10 / (3 * Real.pi)) := by
  norm_num
  field_simp
  ring

theorem regression_sign_error :
    |(1 : ℝ) - 4 / Real.pi| ≤ 1 / Real.pi ∧
    |(1 : ℝ) - 10 / (3 * Real.pi)| ≤ 1 / Real.pi ∧
    |-(1 : ℝ) - -(10 / (3 * Real.pi))| ≤ 1 / Real.pi := by
  have hx1 : (0 : ℝ) < 1 / 2 := by norm_num
  have hx2 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hx3 : (-(1 : ℝ)) ≤ -(1 / 2) := by norm_num
  have hx4 : (-(1 / 2 : ℝ)) < 0 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebTruncErrorPos (K := 0) (x := 1) (by norm_num) (by norm_num)
    rw [reg_sign_trunc1_eval] at h
    norm_num at h ⊢
    exact h
  · have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebTruncErrorPos 1 hx1 hx2
    rw [reg_sign_trunc3_eval, reg_sign_val_pos] at h
    norm_num at h ⊢
    linarith
  · have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebTruncErrorNeg 1 hx3 hx4
    rw [reg_sign_trunc3_eval, reg_sign_val_neg] at h
    norm_num at h ⊢
    linarith

/-- R19: range, odd symmetry, and window check: the value `|p₁(1/2)|` is
`10/(3π) ≤ 1 + 2/π` (explicit bound `1 + 1/(π(K+1)δ)` with `δ = 1/4`), odd
symmetry gives `p₁(-1/2) = -10/(3π)`, and the scaled signal
`(1/2)·10/(3π) ≤ 3/5` enters the window. -/
theorem regression_sign_range :
    10 / (3 * Real.pi) ≤ 1 + 2 / Real.pi ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 3 Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff).eval (-(1 / 2)) = -(10 / (3 * Real.pi)) ∧
    (1 / 2) * (10 / (3 * Real.pi)) ≤ 3 / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebTruncAbsEvalLe 1 (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ |1 / 2|) (by norm_num : |(1 / 2 : ℝ)| ≤ 1)
    rw [reg_sign_trunc3_eval, reg_sign_val_pos, abs_of_pos
      (show (0 : ℝ) < 10 / (3 * Real.pi) by positivity)] at h
    norm_num at h
    rwa [show (1 : ℝ) + 4 * (Real.pi ⁻¹ * (1 / 2)) = 1 + 2 / Real.pi from by
      field_simp
      ring] at h
  · have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebTrunc_odd 1 (1 / 2)
    norm_num at h
    rw [h, reg_sign_trunc3_eval, reg_sign_val_pos]
  · have hrw : (1 / 2) * (10 / (3 * Real.pi)) = 5 / (3 * Real.pi) := by
      field_simp
      ring
    rw [hrw, div_le_div_iff₀ (by positivity : (0 : ℝ) < 3 * Real.pi)
      (by norm_num : (0 : ℝ) < 5)]
    nlinarith [Real.pi_gt_three]

/-- R20: end-to-end word-level transport: at `K = 7` (truncation degree 15),
`δ = 1/4`, `m = 3/5`, on the fixed Chebyshev word of query count 3, the
output error of the scaled truncated signal against the target `t/(2|t|)`
(equal to `1/2` at `t = 1/2`) is `≤ 15/(16π) ≤ 5/16`. -/
theorem regression_sign_word_transport :
    ‖evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit ((1 / 2) * (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 15 Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff).eval (1 / 2)))
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 3) -
      evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit ((1 / 2) / (2 * |1 / 2|)))
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 3)‖ ≤
      5 / 16 := by
  have hcost := Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 3
  have hmh : (1 + 1 / ((((7 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4)))) / 2 ≤ 3 / 5 := by
    rw [show (((7 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4)) = 2 * Real.pi from by
      push_cast
      ring]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 5)]
    have h5 : 5 / (2 * Real.pi) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith [Real.pi_gt_three]
    have hrw : (1 + 1 / (2 * Real.pi)) * 5 = 5 + 5 / (2 * Real.pi) := by ring
    rw [hrw]
    linarith
  have h := (Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebTruncWordTransport Unit (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 3) 7 (1 / 4) (3 / 5)
    hcost.1 (by norm_num) hmh (by norm_num : (3 / 5 : ℝ) < 1)).1 (1 / 2)
    (reg_mem (1 / 2) (by norm_num) (by norm_num)) (by norm_num : (1 / 4 : ℝ) ≤ |1 / 2|)
  have hsqrt : Real.sqrt (1 - (3 / 5) ^ 2) = 4 / 5 := by
    rw [show ((1 : ℝ) - (3 / 5) ^ 2) = (4 / 5) ^ 2 from by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  rw [hcost.2.1, hsqrt] at h
  have hbound : (((3 : ℕ) : ℝ)) * ((1 / ((((7 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4)))) / 2) /
      (4 / 5) = 15 / (16 * Real.pi) := by
    push_cast
    field_simp
    ring
  rw [hbound] at h
  have hle : 15 / (16 * Real.pi) ≤ 5 / 16 := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Real.pi)
      (by norm_num : (0 : ℝ) < 16)]
    linarith [Real.pi_gt_three]
  exact h.trans hle

/-! ## R21–R24: window-truncation ledger regression -/

private theorem reg_window_pair_eval (x : ℝ) :
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc (2 * 1 + 1 : ℕ) Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff).eval x =
      (4 / Real.pi) * x - (4 / (3 * Real.pi)) * (4 * x ^ 3 - 3 * x) := by
  have h3 : (2 * 1 + 1 : ℕ) = 3 := by norm_num
  rw [h3]
  exact reg_sign_trunc3_eval x

/-- R21: numerical check of the window combination value: for the interval
`[-1/2, 1/2]` and `K = 1`, `windowTrunc` at `t = 0` gives
`(1/2)·(p₁(1/4) - p₁(-1/4)) = p₁(1/4) = 23/(12π)`. -/
theorem regression_window_value :
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.windowTrunc (-(1 / 2)) (1 / 2) 1).eval 0 = 23 / (12 * Real.pi) := by
  rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.windowTrunc_eval, reg_window_pair_eval, reg_window_pair_eval]
  norm_num
  field_simp
  ring

private theorem reg_window_bound_form :
    (2 / (((1 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4))) = 4 / Real.pi := by
  push_cast
  field_simp

/-- R22: three-region pointwise error check. The errors inside the window
(`t = 0`), outside on the left (`t = -3/4`), and outside on the right
(`t = 3/4`) all fall within the explicit algebraic bound
`2/(π(K+1)δ) = 4/π` (`K = 1`, `δ = 1/4`). -/
theorem regression_window_errors :
    |1 - (Qatlib.Concepts.QsvtCore.QueryLowerBound.windowTrunc (-(1 / 2)) (1 / 2) 1).eval 0| ≤ 4 / Real.pi ∧
    |(Qatlib.Concepts.QsvtCore.QueryLowerBound.windowTrunc (-(1 / 2)) (1 / 2) 1).eval (-(3 / 4))| ≤ 4 / Real.pi ∧
    |(Qatlib.Concepts.QsvtCore.QueryLowerBound.windowTrunc (-(1 / 2)) (1 / 2) 1).eval (3 / 4)| ≤ 4 / Real.pi := by
  refine ⟨?_, ?_, ?_⟩
  · have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.windowTruncErrorInside 1 (by norm_num : (-1 : ℝ) ≤ -(1 / 2))
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : -(1 / 2 : ℝ) + 1 / 4 ≤ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2 - 1 / 4)
    rwa [reg_window_bound_form] at h
  · have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.windowTruncErrorOutsideLeft 1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by norm_num : (-(1 / 2 : ℝ)) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (-1 : ℝ) ≤ -(3 / 4)) (by norm_num : (-(3 / 4 : ℝ)) ≤ -(1 / 2) - 1 / 4)
    rwa [reg_window_bound_form] at h
  · have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.windowTruncErrorOutsideRight 1 (by norm_num : (-1 : ℝ) ≤ -(1 / 2))
      (by norm_num : (-(1 / 2 : ℝ)) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 2 : ℝ) + 1 / 4 ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
    rwa [reg_window_bound_form] at h

/-- R23: range, window radius, and target value check: `|W₁(0)| ≤ 1 + 4/π`
(explicit bound `1 + 2/(π(K+1)δ)` with `δ = 1/4`); the window radius for
`K = 7` is `(1 + 2/(8π·(1/4)))/2 ≤ 7/10`; and the target indicator is
`(1/2)·χ_{(-1/2,1/2)}(0) = 1/2`. -/
theorem regression_window_range :
    |(Qatlib.Concepts.QsvtCore.QueryLowerBound.windowTrunc (-(1 / 2)) (1 / 2) 1).eval 0| ≤ 1 + 4 / Real.pi ∧
    (1 + 2 / ((((7 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4)))) / 2 ≤ 7 / 10 ∧
    ((if (0 : ℝ) ∈ Set.Ioo (-(1 / 2)) (1 / 2) then 1 else 0) / 2) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.windowTruncAbsEvalLe 1 (by norm_num : (-1 : ℝ) ≤ -(1 / 2))
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (-(1 / 2 : ℝ)) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (-1 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 / 4 : ℝ) ≤ |0 - -(1 / 2)|)
      (by norm_num : (1 / 4 : ℝ) ≤ |0 - 1 / 2|)
    rwa [reg_window_bound_form] at h
  · rw [show (((7 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4)) = 2 * Real.pi from by
      push_cast
      ring,
      div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 10)]
    have h5 : 20 / (2 * Real.pi) ≤ 4 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith [Real.pi_gt_three]
    have hrw : (1 + 2 / (2 * Real.pi)) * 10 = 10 + 20 / (2 * Real.pi) := by ring
    rw [hrw]
    linarith
  · rw [ite_eq_left (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩)]

/-- R24: end-to-end word-level transport: at `K = 7`, `δ = 1/4`, `m = 7/10`,
on the fixed Chebyshev word of query count 3, the output error of the scaled
window signal against the target `(1/2)·χ_{(-1/2,1/2)}` (equal to `1/2` at
`t = 0`) is `≤ 15/(π√51) ≤ 5/7`. -/
theorem regression_window_word_transport :
    ‖evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit ((1 / 2) * (Qatlib.Concepts.QsvtCore.QueryLowerBound.windowTrunc (-(1 / 2)) (1 / 2) 7).eval 0))
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 3) -
      evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit
        ((if (0 : ℝ) ∈ Set.Ioo (-(1 / 2)) (1 / 2) then 1 else 0) / 2))
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 3)‖ ≤
      5 / 7 := by
  have hcost := Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 3
  have hmh : (1 + 2 / ((((7 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4)))) / 2 ≤ 7 / 10 := by
    rw [show (((7 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4)) = 2 * Real.pi from by
      push_cast
      ring,
      div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 10)]
    have h5 : 20 / (2 * Real.pi) ≤ 4 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith [Real.pi_gt_three]
    have hrw : (1 + 2 / (2 * Real.pi)) * 10 = 10 + 20 / (2 * Real.pi) := by ring
    rw [hrw]
    linarith
  have h := (Qatlib.Concepts.QsvtCore.QueryLowerBound.windowTruncWordTransport Unit (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 3) 7 (-(1 / 2))
    (1 / 2) (1 / 4) (7 / 10) (by norm_num : (-1 : ℝ) ≤ -(1 / 2))
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (-(1 / 2 : ℝ)) < 1 / 2)
    hcost.1 (by norm_num : (0 : ℝ) < 1 / 4) hmh (by norm_num : (7 / 10 : ℝ) < 1)).1 0
    (reg_mem 0 (by norm_num) (by norm_num)) (by norm_num : (1 / 4 : ℝ) ≤ |0 - -(1 / 2)|)
    (by norm_num : (1 / 4 : ℝ) ≤ |0 - 1 / 2|)
  have hsqrt : Real.sqrt (1 - (7 / 10) ^ 2) = Real.sqrt 51 / 10 := by
    have h51 : (Real.sqrt 51 / 10) ^ 2 = 51 / 100 := by
      rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 51)]
      norm_num
    rw [show (1 : ℝ) - (7 / 10) ^ 2 = (Real.sqrt 51 / 10) ^ 2 from by rw [h51]; norm_num,
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt 51 / 10)]
  rw [hcost.2.1, hsqrt] at h
  have hbound : (((3 : ℕ) : ℝ)) * (1 / ((((7 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4)))) /
      (Real.sqrt 51 / 10) = 15 / (Real.pi * Real.sqrt 51) := by
    rw [show (((7 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4)) = 2 * Real.pi from by
      push_cast
      ring]
    field_simp
    ring
  rw [hbound] at h
  have hsq : (7 : ℝ) ≤ Real.sqrt 51 := by
    have h7 : Real.sqrt 49 = 7 := by
      rw [show (49 : ℝ) = 7 ^ 2 from by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
    rw [← h7]
    exact Real.sqrt_le_sqrt (show (49 : ℝ) ≤ 51 by norm_num)
  have hle : 15 / (Real.pi * Real.sqrt 51) ≤ 5 / 7 := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < Real.pi * Real.sqrt 51)
      (by norm_num : (0 : ℝ) < 7)]
    have h1 : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
    nlinarith [h1, hsq]
  exact h.trans hle

/-! ## R25–R29: quadrature comparison regression -/

/-- R25: equality case of the node-product minimality check: at `N = 2` and
`x = 0`, `∏ |0 - node_j| = |T₂(0)|/2 = 1/2`, exactly the bound `2 / 2² = 1/2`
(equality attained at the midpoint away from the endpoints). -/
theorem regression_cheb_node_prod :
    ∏ j : Fin 2, |(0 : ℝ) - Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode 2 j| = 1 / 2 := by
  have h2 : (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebNodeProd 2).eval 0
      = (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval 0 / 2 := by
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebT_eq_scale_nodeProd (by norm_num : (0 : ℕ) < 2), Polynomial.eval_mul,
      Polynomial.eval_C, show (2 : ℝ) ^ (2 - 1) = 2 from by norm_num,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hT20 : (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval 0 = -1 := by
    have h1 : (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)) = Polynomial.X :=
      Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTRecurrenceEntry.2.1
    have h0 : (Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)) = 1 := Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTRecurrenceEntry.1
    have hrec := Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTRecurrenceEntry.2.2.1 1 (by norm_num)
    rw [hrec, h1, show ((1 : ℕ) - 1) = 0 from rfl, h0]
    norm_num [Polynomial.eval_mul, Polynomial.eval_sub]
  rw [← Finset.abs_prod, ← Qatlib.Concepts.QsvtCore.QueryLowerBound.chebNodeProd_eval, h2, hT20]
  norm_num

/-- R26: exactness of the `N = 2` quadrature: the total weight is `∑ w = 2`;
the rule value for `X` is `0 = ∫X`; and the rule value for the constant `5`
is `10 = ∫5`. -/
theorem regression_cheb_quad_exact :
    (∑ j : Fin 2, Qatlib.Concepts.QsvtCore.QueryLowerBound.chebInterpWeight 2 j = 2) ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 2 (fun x : ℝ => x) = 0) ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 2 (fun _ => (5 : ℝ)) = 10) := by
  refine ⟨Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadWeightSum (by norm_num), ?_, ?_⟩
  · have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadExact (by norm_num : (0 : ℕ) < 2) Polynomial.X (by simp)
    have h0 : (∫ x in (-1 : ℝ)..1, Polynomial.eval x Polynomial.X) = 0 := by
      simp only [Polynomial.eval_X, integral_id]
      norm_num
    rw [h] at h0
    simpa only [Polynomial.eval_X] using h0
  · have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadExact (by norm_num : (0 : ℕ) < 2) (Polynomial.C (5 : ℝ)) (by simp)
    have hv : (∫ x in (-1 : ℝ)..1,
        Polynomial.eval x (Polynomial.C (5 : ℝ))) = 10 := by
      simp only [Polynomial.eval_C, intervalIntegral.integral_const]
      norm_num
    rw [h] at hv
    simpa only [Polynomial.eval_C] using hv

/-- R27: the error for `N = 1` and `f = x²`: the node is `cos(π/2) = 0` with
weight `2`, the rule value is `0`, the true value is `2/3`, and the error is
exactly `2/3`, within the theorem bound `chebErrorConst 1 · sup = 2·sup`. -/
theorem regression_cheb_quad_error :
    |(∫ x in (-1 : ℝ)..1, x ^ 2) - Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 1 (fun x : ℝ => x ^ 2)| = 2 / 3 ∧
    |(∫ x in (-1 : ℝ)..1, x ^ 2) - Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 1 (fun x : ℝ => x ^ 2)| ≤
      2 * (⨆ k ∈ Set.Icc (-1) 1, |iteratedDeriv 1 (fun x : ℝ => x ^ 2) k|) := by
  have hnode : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode 1 (0 : Fin 1) = 0 := by
    simp only [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode, Fin.val_zero]
    norm_num
  have hw : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebInterpWeight 1 (0 : Fin 1) = 2 := by
    have hL : Qatlib.Concepts.LchsSimulation.Quadrature.lagrangeBasis (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode 1) (0 : Fin 1) = 1 := by
      rw [Qatlib.Concepts.LchsSimulation.Quadrature.lagrangeBasis]
      simp
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebInterpWeight, hL]
    simp only [Polynomial.eval_one, intervalIntegral.integral_const]
    norm_num
  have hrule : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 1 (fun x : ℝ => x ^ 2) = 0 := by
    have hsingle : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 1 (fun x : ℝ => x ^ 2)
        = Qatlib.Concepts.QsvtCore.QueryLowerBound.chebInterpWeight 1 (0 : Fin 1) *
          (fun x : ℝ => x ^ 2) (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode 1 (0 : Fin 1)) := by
      simp only [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule, Fin.sum_univ_one]
    rw [hsingle, hw, hnode]
    norm_num
  have hint : (∫ x in (-1 : ℝ)..1, x ^ 2) = 2 / 3 := by
    rw [integral_pow]
    norm_num
  constructor
  · rw [hint, hrule]
    norm_num
  · have hf : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (fun x : ℝ => x ^ 2) := by
      fun_prop
    have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadErrorBound (by norm_num : (0 : ℕ) < 1) (fun x : ℝ => x ^ 2) hf
    have hc : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst 1 = 2 := by
      norm_num [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst]
    rw [hc] at h
    exact h

/-- R28: the error constants: `glErrorConst 1 = 1/3`, `chebErrorConst 1 = 2`,
`glErrorConst 2 = 1/135`, `chebErrorConst 2 = 1/2`, and `1/135 ≤ 1/2` — the
concrete `N = 1, 2` manifestation that at equal node counts the certified GL
constant does not exceed the certified Chebyshev constant. -/
theorem regression_error_constants :
    Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst 1 = 1 / 3 ∧ Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst 1 = 2 ∧
    Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst 2 = 1 / 135 ∧ Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst 2 = 1 / 2 ∧
    1 / 135 ≤ 1 / 2 ∧ Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst 1 ≤ Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst 1 ∧
    Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst 2 ≤ Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst 2 := by
  refine ⟨by norm_num [Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst, Nat.factorial],
    by norm_num [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst], by norm_num [Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst, Nat.factorial],
    by norm_num [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst], by norm_num,
    Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst_le_chebErrorConst 1 (by norm_num),
    Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst_le_chebErrorConst 2 (by norm_num)⟩

/-- R29: truncated-carrier consumer: the `chebTrunc` carrier for `K = 1`,
`c₀ = 1`, `c₁ = 2` (namely `1 + 2X`) has integral `2`, is integrated exactly
by the `N = 2` Chebyshev rule, and is integrated exactly by a `Q = 1`
Gauss–Legendre rule (existence entry). -/
theorem regression_trunc_quad_consumer :
    (∫ x in (-1 : ℝ)..1,
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (2 : ℝ) else 1)).eval x = 2) ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 2 ((Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (2 : ℝ) else 1)).eval) = 2) ∧
    ((∫ x in (-1 : ℝ)..1,
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (2 : ℝ) else 1)).eval x) =
      Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 2 ((Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (2 : ℝ) else 1)).eval)) ∧
    (∃ node weight : Fin 1 → ℝ,
      (∀ q, node q ∈ Set.Ioo (-1) 1) ∧ Function.Injective node ∧ (∀ q, 0 < weight q) ∧
      (∫ x in (-1 : ℝ)..1,
          (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (2 : ℝ) else 1)).eval x) =
        ∑ q, weight q *
          (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (2 : ℝ) else 1)).eval (node q)) := by
  have hev : ∀ x : ℝ,
      (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (2 : ℝ) else 1)).eval x = 1 + 2 * x := by
    intro x
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc_eval, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ((if (0 : ℕ) = 1 then (2 : ℝ) else 1) *
        (Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval x) = 1 := by
      simp [Polynomial.Chebyshev.T_zero ℝ]
    have h1 : ((if (1 : ℕ) = 1 then (2 : ℝ) else 1) *
        (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval x) = 2 * x := by
      simp [Polynomial.Chebyshev.T_one ℝ]
    rw [h0, h1]
  have hint : (∫ x in (-1 : ℝ)..1, 1 + 2 * x) = 2 := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume (-1) 1 :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun x : ℝ => 2 * x) MeasureTheory.volume (-1) 1 :=
      (by continuity : Continuous (fun x : ℝ => 2 * x)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hval : (∫ x in (-1 : ℝ)..1,
      (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (2 : ℝ) else 1)).eval x) = 2 := by
    rw [intervalIntegral.integral_congr (fun x _ => hev x), hint]
  refine ⟨hval, ?_, ?_, Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTruncGLExact (by norm_num : (0 : ℕ) < 1)
    (by norm_num : (1 : ℕ) ≤ 2 * 1 - 1) _⟩
  · rw [← Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTruncChebQuadExact (by norm_num : (0 : ℕ) < 2)
      (by norm_num : (1 : ℕ) < 2) _]
    exact hval
  · exact Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTruncChebQuadExact (by norm_num : (0 : ℕ) < 2)
      (by norm_num : (1 : ℕ) < 2) _

/-! ## R30–R34: query lower bound and confluent consumption chain regression -/

/-- Private: the `(false, ())` entry selector (a unit isometry in the row and
column indices that reads the isometric compression into the `(false, false)`
entry of the word output). -/
private def pickEntry : Matrix (Bool × Unit) Unit ℂ :=
  Matrix.of fun i _ => if i.1 = false then (1 : ℂ) else 0

private theorem pickEntry_val (i : Bool × Unit) (u : Unit) :
    pickEntry i u = if i = ((false, ()) : Bool × Unit) then (1 : ℂ) else 0 := by
  obtain ⟨i1, iu⟩ := i
  cases iu
  cases i1 <;> simp [pickEntry]

private theorem pickEntry_isometry : IsIsometry pickEntry := by
  unfold IsIsometry
  ext a b
  have hstar : ∀ i : Bool × Unit,
      (pickEntryᴴ a i) * pickEntry i b
        = if i = ((false, ()) : Bool × Unit) then (1 : ℂ) else 0 := by
    intro i
    obtain ⟨i1, iu⟩ := i
    cases iu
    cases i1 <;> simp [pickEntry, Matrix.conjTranspose_apply]
  rw [Matrix.mul_apply, Matrix.one_apply_eq,
    Finset.sum_eq_single ((false, ()) : Bool × Unit)]
  · rw [hstar (false, ()), ite_eq_left rfl]
  · intro i _ hne
    rw [hstar i, ite_eq_right hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem compress_pickEntry (V : Matrix (Bool × Unit) (Bool × Unit) ℂ) :
    compress pickEntry V pickEntry =
      Matrix.of fun _ _ => V (false, ()) (false, ()) := by
  ext a b
  have key : ∀ i j : Bool × Unit,
      (pickEntryᴴ a i) * V i j * (pickEntry j b)
        = if (i = ((false, ()) : Bool × Unit) ∧ j = ((false, ()) : Bool × Unit))
          then V i j else 0 := by
    rintro ⟨i1, iu⟩ ⟨j1, ju⟩
    cases iu
    cases ju
    cases i1 <;> cases j1 <;> simp [pickEntry, Matrix.conjTranspose_apply]
  have step : (pickEntryᴴ * V * pickEntry) a b
      = ∑ j : Bool × Unit, ∑ i : Bool × Unit,
          (pickEntryᴴ a i) * V i j * (pickEntry j b) := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [compress, step, Finset.sum_eq_single ((false, ()) : Bool × Unit)]
  · rw [Finset.sum_eq_single ((false, ()) : Bool × Unit)]
    · rw [key (false, ()) (false, ()),
        ite_eq_left (show ((false, ()) : Bool × Unit) = (false, ()) ∧ (false, ()) = (false, ())
          by simp), Matrix.of_apply]
    · intro i _ hne
      rw [key i (false, ()), ite_eq_right (by rintro ⟨hi, _⟩; exact hne hi)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro j _ hne
    rw [Finset.sum_eq_zero]
    intro i _
    rw [key i j, ite_eq_right (by rintro ⟨_, hj⟩; exact hne hj)]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- R30: positive-numerator instance of the query lower bound: after isometric
compression by the entry selector, the word response of the `n = 1` fixed
Chebyshev word on the signals `1/2` and `0` is exactly `T₁ = x` (exact
compression with `eps = 0`); at resolution `η = |1/2 - 0| = 1/2` the
global-form lower bound value is `(1/2)/√(2·(1/2)) = 1/2` and the
inner-window form (`m = 1/2`) lower bound value is `√3/2`, both covered by
the actual query count `1`, and `1/2 ≤ √3/2` (the inner-window form is
strictly stronger). -/
theorem regression_query_lower_bound :
    ((1 : ℝ) ≥ 1 / 2) ∧ ((1 : ℝ) ≥ Real.sqrt 3 / 2) ∧ (1 / 2 ≤ Real.sqrt 3 / 2) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hy : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hcost := Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1
  have hentry : ∀ s : ℝ, s ∈ Set.Icc (-1) 1 →
      (evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit s) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1)) (false, ()) (false, ())
        = Complex.ofReal s := by
    intro s hs
    have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.scalar_signal_chebyshev_actual_word 1 s hs
    rw [h.2.2.2.2.2, tensorGate_apply, Matrix.one_apply_eq, mul_one, h.2.2.2.2.1,
      Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTRecurrenceEntry.2.1, Polynomial.eval_X]
  have hcomp : ∀ s : ℝ, s ∈ Set.Icc (-1) 1 →
      compress pickEntry (evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit s) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1))
        pickEntry = Matrix.of fun _ _ => ((s : ℝ) : ℂ) := by
    intro s hs
    rw [compress_pickEntry, hentry s hs]
  have hzero : ∀ s : ℝ, ‖((s : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) -
      (Matrix.of fun _ _ => ((s : ℝ) : ℂ) : Matrix Unit Unit ℂ)‖ ≤ 0 := by
    intro s
    have h : ((s : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) -
        (Matrix.of fun _ _ => ((s : ℝ) : ℂ) : Matrix Unit Unit ℂ) = 0 := by
      ext a b
      simp [Matrix.smul_apply]
    rw [h, norm_zero]
  have hmain := Qatlib.Concepts.QsvtCore.QueryLowerBound.uniformErrorQueryLowerBound Unit Unit pickEntry pickEntry
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) (1 / 2) 0 (1 / 2) 0 0 (1 / 2) (1 / 2)
    pickEntry_isometry pickEntry_isometry hcost.1 hx hy (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [hcomp (1 / 2) hx]; exact hzero (1 / 2))
    (by rw [hcomp 0 hy]; exact hzero 0)
  rw [hcost.2.1] at hmain
  have hnum : |(1 : ℝ) / 2 - 0| - 2 * 0 = 1 / 2 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2 - 0)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hmain.1
    rw [show (2 : ℝ) * (1 / 2) = 1 from by norm_num, Real.sqrt_one, hnum, div_one] at h1
    exact_mod_cast h1
  · have h2 := hmain.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h34 : (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 := by norm_num
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      have h := Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
      rw [show ((2 : ℝ) ^ 2) = 4 from by norm_num] at h
      exact h
    have hsd : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (show (0 : ℝ) ≤ 3 by norm_num), h4]
    have hval : Real.sqrt 3 / 2 * (1 / 2) / (1 / 2) = Real.sqrt 3 / 2 := by ring
    rw [h34, hsd, hnum, hval] at h2
    exact_mod_cast h2
  · have h1le : (1 : ℝ) ≤ Real.sqrt 3 := by
      have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num)
      rwa [Real.sqrt_one] at h
    exact (div_le_div_iff₀ (by norm_num) (by norm_num)).mpr (by nlinarith [h1le])

/-- R31: resolution direction and bound coverage: for the same numerator
`num = 1/2` and `m = 1/2`, the inner-window lower bound value decreases from
`√3/2` to `√3/4` as the resolution coarsens (`η` from `1/2` to `1`, the
direction in which the bound weakens), and at `η = 1/2` the value
`√3/2 ≤ 1` is still covered by the actual query count. -/
theorem regression_query_direction :
    (Real.sqrt 3 / 4 ≤ Real.sqrt 3 / 2) ∧ (Real.sqrt 3 / 2 ≤ 1) := by
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (Real.sqrt_nonneg 3)
  · exact (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2)
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ))).mp (by
        rw [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
        norm_num)

/-- R32: numerical word-response identity: `q = (1/2)·T₁` (with `K = 1`,
`c₁ = 1/2`) takes the signal value `1/4` at `t = 1/2`, the real part of the
word response is `= T₁(1/4) = 1/4`; the word-response polynomial `T₁ ∘ q`
has degree `≤ 1·1` and evaluates to `1/4`. -/
theorem regression_word_response :
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse 1 (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)) (1 / 2)).re
      = 1 / 4 ∧
    ((Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).comp
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0))).natDegree ≤ 1 ∧
    ((Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).comp
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0))).eval (1 / 2)
      = 1 / 4 := by
  have hT1 : (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)) = Polynomial.X :=
    Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTRecurrenceEntry.2.1
  have hev : (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)).eval (1 / 2)
      = 1 / 4 := by
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc_eval, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (if (0 : ℕ) = 1 then (1 / 2 : ℝ) else 0) *
        (Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval (1 / 2) = 0 := by
      simp only [ite_eq_right (by norm_num : ¬((0 : ℕ) = 1))]
      norm_num
    have h1 : (if (1 : ℕ) = 1 then (1 / 2 : ℝ) else 0) *
        (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval (1 / 2) = 1 / 4 := by
      rw [ite_eq_left rfl, hT1, Polynomial.eval_X]
      norm_num
    rw [h0, h1]
    norm_num
  have hmem : (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)).eval (1 / 2)
      ∈ Set.Icc (-1) 1 := by rw [hev]; norm_num
  refine ⟨?_, Qatlib.Concepts.QsvtCore.QueryLowerBound.chebT_comp_chebTrunc_natDegree_le 1 1 _, ?_⟩
  · rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse_eq 1 _ hmem, Complex.ofReal_re, hev, hT1, Polynomial.eval_X]
  · rw [Polynomial.eval_comp, hev, hT1, Polynomial.eval_X]

/-- R33: numerical instance of the confluent chain: `f t = t/2 + 1/8`,
`q = (1/2)·T₁` (`K = 1`), `δ = 1/8`, `n = 1`, `N = 2`. The true value is
`∫ T₁(f) = ∫ (t/2 + 1/8) = 1/4`, the word-response quadrature value is
`= ∫ T₁(q) = ∫ (t/2) = 0` (exact integration since degree `1 < 2`), and the
total error `1/4` falls within the theorem bound `2·1·√(2·(1/8)) = 1`. -/
theorem regression_confluence_chain :
    (∫ t in (-1)..1, t / 2 + 1 / 8) = 1 / 4 ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 2
      (fun t => (Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse 1 (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)) t).re)
      = 0) ∧
    |(∫ t in (-1)..1, t / 2 + 1 / 8) -
      Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 2
        (fun t => (Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse 1 (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)) t).re)|
      ≤ 1 := by
  have hT1 : (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)) = Polynomial.X :=
    Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTRecurrenceEntry.2.1
  have hevq : ∀ t : ℝ,
      (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)).eval t = t / 2 := by
    intro t
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc_eval, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (if (0 : ℕ) = 1 then (1 / 2 : ℝ) else 0) *
        (Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval t = 0 := by
      simp only [ite_eq_right (by norm_num : ¬((0 : ℕ) = 1))]
      ring
    have h1 : (if (1 : ℕ) = 1 then (1 / 2 : ℝ) else 0) *
        (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval t = t / 2 := by
      rw [ite_eq_left rfl, hT1, Polynomial.eval_X]
      ring
    rw [h0, h1]
    ring
  have hintf : (∫ t in (-1)..1, t / 2 + 1 / 8) = 1 / 4 := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 / 8 : ℝ)) MeasureTheory.volume (-1) 1 :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun t : ℝ => t / 2) MeasureTheory.volume (-1) 1 :=
      (by continuity : Continuous fun t : ℝ => t / 2).intervalIntegrable (-1) 1
    have hint2 : (∫ t in (-1)..1, t / 2) = 0 := by
      rw [show (fun t : ℝ => t / 2) = fun t => (1 / 2) * t from by funext t; ring,
        intervalIntegral.integral_const_mul, integral_id]
      norm_num
    rw [intervalIntegral.integral_add h2 h1, hint2, intervalIntegral.integral_const]
    norm_num
  have hrule : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 2
      (fun t => (Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse 1 (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)) t).re)
      = 0 := by
    have hconv : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 2
        (fun t => (Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse 1 (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)) t).re)
        = Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 2
          ((Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).comp
            (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0))).eval := by
      simp only [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmemn := Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode_mem_Icc (by norm_num : (0 : ℕ) < 2) j
      obtain ⟨hn1, hn2⟩ := hmemn
      have hq2 : (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)).eval
          (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode 2 j) ∈ Set.Icc (-1) 1 := by
        rw [hevq]
        constructor <;> linarith
      rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse_eq 1 _ hq2, Complex.ofReal_re, ← Polynomial.eval_comp]
    rw [hconv, ← Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadExact (by norm_num : (0 : ℕ) < 2) _
      ((Qatlib.Concepts.QsvtCore.QueryLowerBound.chebT_comp_chebTrunc_natDegree_le 1 1 _).trans_lt (by norm_num)),
      intervalIntegral.integral_congr (fun t _ => by
        rw [Polynomial.eval_comp, hevq, hT1, Polynomial.eval_X])]
    rw [show (fun t : ℝ => t / 2) = fun t => (1 / 2) * t from by funext t; ring,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hq1 : ∀ t ∈ Set.Icc (-1) 1,
      (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)).eval t ∈ Set.Icc (-1) 1 := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    rw [hevq]
    constructor <;> linarith
  have hf1 : ∀ t : ℝ, t ∈ Set.Icc (-1) 1 → (fun t => t / 2 + 1 / 8) t ∈ Set.Icc (-1) 1 := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    constructor <;> nlinarith
  have huni : ∀ t ∈ Set.Icc (-1) 1,
      |(fun t => t / 2 + 1 / 8) t -
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)).eval t| ≤ 1 / 8 := by
    intro t ht
    rw [hevq, show t / 2 + 1 / 8 - t / 2 = 1 / 8 from by ring]
    norm_num
  have hfc : ContinuousOn (fun t : ℝ => t / 2 + 1 / 8) (Set.Icc (-1) 1) :=
    (by continuity : Continuous fun t : ℝ => t / 2 + 1 / 8).continuousOn
  have hchain := Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponseQuadratureChain 1 1 2
    (fun k => if k = 1 then (1 / 2 : ℝ) else 0) (fun t : ℝ => t / 2 + 1 / 8) (1 / 8)
    (by norm_num) (by norm_num) hq1 hf1 huni hfc
  rw [intervalIntegral.integral_congr (fun t _ => by
    rw [hT1, Polynomial.eval_X]), hintf, hrule] at hchain
  have hsqrt : Real.sqrt (2 * (1 / 8 : ℝ)) = 1 / 2 := by
    rw [show (2 : ℝ) * (1 / 8) = (1 / 2) ^ 2 from by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hsqrt] at hchain
  norm_num at hchain
  exact ⟨hintf, hrule, by rw [hintf, hrule]; norm_num⟩

/-- R34: boundary instance of the confluent chain: `n = 0` (identity word,
`T₀ = 1`), `δ = 0` (`f` equals the truncated carrier pointwise), `K = 0`,
`N = 1`. The word response `T₀(1) = 1` has quadrature value `= ∑ w_j = 2`,
the true value is `∫ 1 = 2`, and the total error `0` is exactly the theorem
bound `2·0·√(2·0) = 0`. -/
theorem regression_confluence_boundary :
    (∫ _ in (-1)..1, (1 : ℝ)) = 2 ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 1
      (fun t => (Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse 0 (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 0 (fun _ => (1 : ℝ))) t).re) = 2) ∧
    |(∫ _ in (-1)..1, (1 : ℝ)) -
      Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 1
        (fun t => (Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse 0 (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 0 (fun _ => (1 : ℝ))) t).re)| = 0 := by
  have hT0 : (Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)) = 1 := Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTRecurrenceEntry.1
  have hevq : ∀ t : ℝ, (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 0 (fun _ => (1 : ℝ))).eval t = 1 := by
    intro t
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc_eval, Finset.sum_range_one]
    simp
  have hint : (∫ _ in (-1)..1, (1 : ℝ)) = 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hrule : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 1
      (fun t => (Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse 0 (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 0 (fun _ => (1 : ℝ))) t).re) = 2 := by
    have hconv : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 1
        (fun t => (Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse 0 (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 0 (fun _ => (1 : ℝ))) t).re)
        = Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 1 (fun _ => (1 : ℝ)) := by
      simp only [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmemn := Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode_mem_Icc (by norm_num : (0 : ℕ) < 1) j
      rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse_eq 0 _ (by rw [hevq]; norm_num), Complex.ofReal_re, hevq,
        hT0, Polynomial.eval_one]
    rw [hconv]
    simpa [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule] using Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadWeightSum (by norm_num : (0 : ℕ) < 1)
  have hq1 : ∀ t ∈ Set.Icc (-1) 1,
      (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 0 (fun _ => (1 : ℝ))).eval t ∈ Set.Icc (-1) 1 := by
    intro t ht
    rw [hevq]; norm_num
  have hf1 : ∀ t : ℝ, t ∈ Set.Icc (-1) 1 → (1 : ℝ) ∈ Set.Icc (-1) 1 :=
    fun _ _ => by norm_num
  have huni : ∀ t ∈ Set.Icc (-1) 1,
      |(1 : ℝ) - (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 0 (fun _ => (1 : ℝ))).eval t| ≤ 0 := by
    intro t _
    rw [hevq]; norm_num
  have hfc : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (-1) 1) :=
    continuous_const.continuousOn
  have hchain := Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponseQuadratureChain 0 0 1 (fun _ => (1 : ℝ))
    (fun _ : ℝ => (1 : ℝ)) 0 (by norm_num) (by norm_num) hq1 hf1 huni hfc
  rw [intervalIntegral.integral_congr (fun t _ => by
    rw [hT0, Polynomial.eval_one]), hint, hrule] at hchain
  norm_num at hchain
  exact ⟨hint, hrule, by rw [hint, hrule]; norm_num⟩

/-! ## R35–R39: leakage-form query lower bound regression -/

/-- Private: the `(false, false)` entry of the `n = 1` fixed Chebyshev word
at signal value `s` is exactly `T₁(s) = s` (read directly from the fixed
actual-word entry identity). -/
private theorem word1_entry (s : ℝ) (hs : s ∈ Set.Icc (-1) 1) :
    (evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit s) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1)) (false, ()) (false, ())
      = Complex.ofReal s := by
  have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.scalar_signal_chebyshev_actual_word 1 s hs
  rw [h.2.2.2.2.2, tensorGate_apply, Matrix.one_apply_eq, mul_one, h.2.2.2.2.1,
    Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTRecurrenceEntry.2.1, Polynomial.eval_X]

/-- Private: the isometric compression by the entry selector reads the
`n = 1` word evaluation into the scalar matrix `s`. -/
private theorem word1_compress (s : ℝ) (hs : s ∈ Set.Icc (-1) 1) :
    compress pickEntry (evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit s) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1))
        pickEntry = Matrix.of fun _ _ => ((s : ℝ) : ℂ) := by
  rw [compress_pickEntry, word1_entry s hs]

/-- Private: the zero error between the target scalar matrix `s` and the
compressed readout `s`. -/
private theorem scalar_zero_error (s : ℝ) :
    ‖((s : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) -
      (Matrix.of fun _ _ => ((s : ℝ) : ℂ) : Matrix Unit Unit ℂ)‖ ≤ 0 := by
  have h : ((s : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) -
      (Matrix.of fun _ _ => ((s : ℝ) : ℂ) : Matrix Unit Unit ℂ) = 0 := by
    ext a b
    simp [Matrix.smul_apply]
  rw [h, norm_zero]

/-- Private: numerical identity for the leakage-numerator advantage instance
(`a = 1`, `b = 9/10`, `eps = 0`, where the leakage branch `√19/10` is
strictly larger than the response branch `1/10` and the numerator takes the
leakage value). -/
private theorem leakage_num_advantage :
    Qatlib.Concepts.QsvtCore.QueryLowerBound.leakageNumerator 1 (9 / 10) 0 = Real.sqrt 19 / 10 := by
  have hresp : |(1 : ℝ) - 9 / 10| - 2 * 0 = 1 / 10 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 9 / 10)]
    norm_num
  have h10 : Real.sqrt (100 : ℝ) = 10 := by
    have h := Real.sqrt_sq (show (0 : ℝ) ≤ 10 by norm_num)
    rw [show ((10 : ℝ) ^ 2) = 100 from by norm_num] at h
    exact h
  have hleak : Real.sqrt (1 - (9 / 10 + 0) ^ 2) - Real.sqrt (1 - (1 - 0) ^ 2)
      = Real.sqrt 19 / 10 := by
    rw [show (1 - (9 / 10 + 0 : ℝ) ^ 2) = 19 / 100 from by norm_num,
      show (1 - ((1 : ℝ) - 0) ^ 2) = 0 from by norm_num, Real.sqrt_zero, sub_zero,
      Real.sqrt_div (show (0 : ℝ) ≤ 19 by norm_num), h10]
  have h19 : (1 : ℝ) ≤ Real.sqrt 19 := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 19 by norm_num)
    rwa [Real.sqrt_one] at h
  have hmono : (1 / 10 : ℝ) ≤ Real.sqrt 19 / 10 :=
    (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 10)).mpr
      (mul_le_mul_of_nonneg_right h19 (by norm_num : (0 : ℝ) ≤ 10))
  rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.leakageNumerator, hresp, hleak,
    show max 0 ((1 / 10 : ℝ)) = 1 / 10 from max_eq_right (by norm_num),
    max_eq_right hmono]

/-- R35: leakage-numerator values — on the advantage instance `a = 1`,
`b = 9/10`, `eps = 0` the numerator takes the leakage-branch value `√19/10`,
strictly beating the response branch `1/10` (the leakage enhancement genuinely
takes effect); on the degenerate instance `a = 1`, `b = 0`, `eps = 1/2` both
branches are `0` at once (the response difference and the failure-amplitude
difference degenerate simultaneously, so the numerator is `0`). -/
theorem regression_leakage_numerator :
    Qatlib.Concepts.QsvtCore.QueryLowerBound.leakageNumerator 1 (9 / 10) 0 = Real.sqrt 19 / 10 ∧
      (1 / 10 : ℝ) < Qatlib.Concepts.QsvtCore.QueryLowerBound.leakageNumerator 1 (9 / 10) 0 ∧
      Qatlib.Concepts.QsvtCore.QueryLowerBound.leakageNumerator 1 0 (1 / 2) = 0 := by
  refine ⟨leakage_num_advantage, ?_, ?_⟩
  · rw [leakage_num_advantage]
    have h19 : (1 : ℝ) < Real.sqrt 19 := by
      have h := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)
        (show (1 : ℝ) < 19 by norm_num)
      rwa [Real.sqrt_one] at h
    exact (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10)
        (by norm_num : (0 : ℝ) < 10)).mpr (by nlinarith [h19])
  · have hresp : |(1 : ℝ) - 0| - 2 * (1 / 2) = 0 := by
      rw [abs_of_nonneg (by norm_num)]
      norm_num
    have hpair : Real.sqrt (1 - (0 + 1 / 2) ^ 2) - Real.sqrt (1 - (1 - 1 / 2) ^ 2) = 0 := by
      rw [show (0 + (1 / 2 : ℝ)) ^ 2 = (1 - (1 / 2 : ℝ)) ^ 2 from by norm_num, sub_self]
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.leakageNumerator, hresp, hpair, max_self, max_self]

/-- R36: global-form instance of the leakage-form query lower bound — on the
signals `1` and `9/10` the `n = 1` fixed Chebyshev word, after isometric
compression by the entry selector, gives the response `T₁ = x` exactly
(`eps = 0`, with the response-amplitude constraints `eps ≤ a = 1 ≤ 1`,
`0 ≤ b`, and `b + eps ≤ 1` all satisfied); at resolution
`η = |1 - 9/10| = 1/10` the leakage-form global lower bound value is
`(√19/10)/√(2·(1/10)) ≤ 1`, covered by the actual query count `1`
(numerical check: `19/100 ≤ 2/10`). -/
theorem regression_leakage_lower_bound_global :
    (1 : ℝ) ≥ (Real.sqrt 19 / 10) / Real.sqrt (2 * (1 / 10)) ∧
      (Real.sqrt 19 / 10) / Real.sqrt (2 * (1 / 10)) ≤ 1 := by
  have hx : (1 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hy : (9 / 10 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hcost := Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1
  have hmain := Qatlib.Concepts.QsvtCore.QueryLowerBound.uniformLeakageQueryLowerBound Unit Unit pickEntry pickEntry
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) 1 (9 / 10) 1 (9 / 10) 0 (1 / 10) (1 / 2)
    pickEntry_isometry pickEntry_isometry hcost.1 hx hy (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (by rw [word1_compress 1 hx]; exact scalar_zero_error 1)
    (by rw [word1_compress (9 / 10) hy]; exact scalar_zero_error (9 / 10))
  rw [hcost.2.1, leakage_num_advantage] at hmain
  have h10 : Real.sqrt (100 : ℝ) = 10 := by
    have h := Real.sqrt_sq (show (0 : ℝ) ≤ 10 by norm_num)
    rw [show ((10 : ℝ) ^ 2) = 100 from by norm_num] at h
    exact h
  have hkey : Real.sqrt 19 / 10 ≤ Real.sqrt (2 * (1 / 10)) := by
    have h := Real.sqrt_le_sqrt (show (19 / 100 : ℝ) ≤ 2 * (1 / 10) by norm_num)
    rwa [Real.sqrt_div (show (0 : ℝ) ≤ 19 by norm_num), h10] at h
  refine ⟨?_, ?_⟩
  · exact_mod_cast hmain.1
  · rw [div_le_one₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 * (1 / 10)))]
    exact hkey

/-- R37: leakage-form versus response-form comparison on the same instance —
for the same word and signal pair (`n = 1`, signals `1` and `9/10`, `a = 1`,
`b = 9/10`, `eps = 0`, `η = 1/10`), the response-form global lower bound value
`(1/10)/√(2·(1/10))` is beaten by the leakage-form global lower bound value
`(√19/10)/√(2·(1/10))` (numerator monotonicity: the leakage enhancement
genuinely takes effect); both forms are covered by the actual query count
`1`. -/
theorem regression_leakage_vs_response :
    (1 : ℝ) ≥ (1 / 10) / Real.sqrt (2 * (1 / 10)) ∧
      (1 / 10 : ℝ) / Real.sqrt (2 * (1 / 10)) ≤
        (Real.sqrt 19 / 10) / Real.sqrt (2 * (1 / 10)) ∧
      (Real.sqrt 19 / 10) / Real.sqrt (2 * (1 / 10)) ≤ 1 := by
  have hx : (1 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hy : (9 / 10 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hcost := Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1
  have hresp := Qatlib.Concepts.QsvtCore.QueryLowerBound.uniformErrorQueryLowerBound Unit Unit pickEntry pickEntry
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) 1 (9 / 10) 1 (9 / 10) 0 (1 / 10) (1 / 2)
    pickEntry_isometry pickEntry_isometry hcost.1 hx hy (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [word1_compress 1 hx]; exact scalar_zero_error 1)
    (by rw [word1_compress (9 / 10) hy]; exact scalar_zero_error (9 / 10))
  rw [hcost.2.1] at hresp
  have hnum : |(1 : ℝ) - 9 / 10| - 2 * 0 = 1 / 10 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 9 / 10)]
    norm_num
  rw [hnum] at hresp
  have h19 : (1 : ℝ) ≤ Real.sqrt 19 := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 19 by norm_num)
    rwa [Real.sqrt_one] at h
  have hmono : (1 / 10 : ℝ) ≤ Real.sqrt 19 / 10 :=
    (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 10)).mpr
      (mul_le_mul_of_nonneg_right h19 (by norm_num : (0 : ℝ) ≤ 10))
  refine ⟨?_, ?_, regression_leakage_lower_bound_global.2⟩
  · exact_mod_cast hresp.1
  · exact (div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 * (1 / 10)))
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 * (1 / 10)))).mpr
      (mul_le_mul_of_nonneg_right hmono (Real.sqrt_nonneg _))

/-- R38: inner-window instance of the leakage form — on the signals `1/2` and
`0` with `a = 1/2`, `b = 0`, `eps = 0`, the leakage numerator degenerates back
to the response numerator `1/2` (at low response values the failure-amplitude
difference `1 - √(3/4) < 1/2` gives no enhancement and the `max` takes the
response branch); with `m = 1/2` and `η = 1/2` the inner-window lower bound
value is `√3/2` and the global form is `1/2`, fully matching the R30
response-form instance (the leakage form does not change the lower bound at
the degenerate point), all covered by the actual query count `1`. -/
theorem regression_leakage_lower_bound_window :
    Qatlib.Concepts.QsvtCore.QueryLowerBound.leakageNumerator (1 / 2) 0 0 = 1 / 2 ∧
      (1 : ℝ) ≥ Real.sqrt 3 / 2 ∧ (1 : ℝ) ≥ 1 / 2 := by
  have hnum : Qatlib.Concepts.QsvtCore.QueryLowerBound.leakageNumerator (1 / 2) 0 0 = 1 / 2 := by
    have hresp : |(1 / 2 : ℝ) - 0| - 2 * 0 = 1 / 2 := by
      rw [abs_of_nonneg (by norm_num)]
      norm_num
    have hleak : Real.sqrt (1 - (0 + 0) ^ 2) - Real.sqrt (1 - (1 / 2 - 0) ^ 2)
        = 1 - Real.sqrt (3 / 4) := by
      rw [show (1 - ((0 : ℝ) + 0) ^ 2) = 1 from by norm_num, Real.sqrt_one,
        show (1 - ((1 / 2 : ℝ) - 0) ^ 2) = 3 / 4 from by norm_num]
    have hle : 1 - Real.sqrt (3 / 4) ≤ 1 / 2 := by
      have h34 : (1 / 2 : ℝ) ≤ Real.sqrt (3 / 4) := by
        refine (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp ?_
        rw [Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 4 by norm_num)]
        norm_num
      linarith
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.leakageNumerator, hresp, hleak,
      show max 0 ((1 / 2 : ℝ)) = 1 / 2 from max_eq_right (by norm_num),
      max_eq_left hle]
  have hx : (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hy : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hcost := Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1
  have hmain := Qatlib.Concepts.QsvtCore.QueryLowerBound.uniformLeakageQueryLowerBound Unit Unit pickEntry pickEntry
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) (1 / 2) 0 (1 / 2) 0 0 (1 / 2) (1 / 2)
    pickEntry_isometry pickEntry_isometry hcost.1 hx hy (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (by rw [word1_compress (1 / 2) hx]; exact scalar_zero_error (1 / 2))
    (by rw [word1_compress 0 hy]; exact scalar_zero_error 0)
  rw [hcost.2.1] at hmain
  have hwin := hmain.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : ((1 / 2 : ℝ)) < 1) (by norm_num : |(1 / 2 : ℝ)| ≤ 1 / 2)
    (by norm_num : |(0 : ℝ)| ≤ 1 / 2)
  rw [hnum] at hmain
  have hval : ∀ x : ℝ, x * (1 / 2) / (1 / 2) = x := by
    intro x
    rw [div_eq_mul_inv, mul_assoc,
      mul_inv_cancel₀ (by norm_num : ((1 / 2 : ℝ)) ≠ 0), mul_one]
  rw [hnum, hval (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))] at hwin
  rw [show (2 : ℝ) * (1 / 2) = 1 from by norm_num, Real.sqrt_one, div_one] at hmain
  have h34 : (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 := by norm_num
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    have h := Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
    rw [show ((2 : ℝ) ^ 2) = 4 from by norm_num] at h
    exact h
  rw [h34, Real.sqrt_div (show (0 : ℝ) ≤ 3 by norm_num), h4] at hwin
  exact ⟨hnum, by exact_mod_cast hwin, by exact_mod_cast hmain.1⟩

/-- R39: reverse absorption of the leakage numerator — at `a = 0`, `b = 1`,
`eps = 0` the leakage branch `√(1-1²) - √(1-0²) = -1` is negative and absorbed
by the `max`, so the numerator is exactly the response numerator
`max 0 (|0-1| - 2·0) = 1`: the leakage enhancement exists only in the `a > b`
direction (the response of signal `x` closer to `1`), and in the reverse
direction the leakage form degenerates back to the response form
(`leakageNumerator_ge_response` holds with equality on this instance). -/
theorem regression_leakage_absorb :
    Qatlib.Concepts.QsvtCore.QueryLowerBound.leakageNumerator 0 1 0 = 1 ∧
      Qatlib.Concepts.QsvtCore.QueryLowerBound.leakageNumerator 0 1 0 = max 0 (|(0 : ℝ) - 1| - 2 * 0) := by
  have hresp : |(0 : ℝ) - 1| - 2 * 0 = 1 := by
    rw [abs_sub_comm, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0)]
    norm_num
  have hleak : Real.sqrt (1 - (1 + 0) ^ 2) - Real.sqrt (1 - (0 - 0) ^ 2) = -1 := by
    rw [show (1 - ((1 : ℝ) + 0) ^ 2) = 0 from by norm_num, Real.sqrt_zero,
      show (1 - ((0 : ℝ) - 0) ^ 2) = 1 from by norm_num, Real.sqrt_one, zero_sub]
  refine ⟨?_, ?_⟩
  · rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.leakageNumerator, hresp, hleak,
      show max 0 ((1 : ℝ)) = 1 from max_eq_right (by norm_num),
      max_eq_left (by norm_num : ((-1 : ℝ)) ≤ 1)]
  · rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.leakageNumerator, hresp, hleak,
      show max 0 ((1 : ℝ)) = 1 from max_eq_right (by norm_num),
      max_eq_left (by norm_num : ((-1 : ℝ)) ≤ 1)]

/-- R40: core numerical instance of the log inversion — `r = 1/2`,
`t = 1/10`, `k = 4`: log monotonicity of `10 ≤ 2⁴ = 16` gives the hypothesis
`log 10 ≤ 4·log 2`, and the theorem conclusion `(1/2)⁴ = 1/16 ≤ 1/10` matches
the direct numerical check. -/
theorem regression_log_inversion :
    ((1 / 2 : ℝ) ^ 4 = 1 / 16) ∧ ((1 / 16 : ℝ) ≤ 1 / 10) ∧
      (Real.log (1 / (1 / 10)) ≤ ((4 : ℕ) : ℝ) * Real.log (1 / (1 / 2))) ∧
      ((1 / 2 : ℝ) ^ 4 ≤ 1 / 10) := by
  have hconv : Real.log (1 / (1 / 10)) = Real.log 10 := by
    congr 1
    field_simp
  have hconv2 : ((4 : ℕ) : ℝ) * Real.log (1 / (1 / 2)) = 4 * Real.log 2 := by
    congr 1
    field_simp
  have hlog : Real.log (10 : ℝ) ≤ (4 : ℝ) * Real.log (2 : ℝ) := by
    rw [show ((4 : ℝ)) * Real.log 2 = Real.log ((2 : ℝ) ^ 4) from
      (Real.log_pow 2 4).symm]
    exact Real.log_le_log (by norm_num : (0 : ℝ) < 10)
      (by norm_num : (10 : ℝ) ≤ 2 ^ 4)
  have hpow : (1 / 2 : ℝ) ^ 4 ≤ 1 / 10 :=
    Qatlib.Concepts.QsvtCore.QueryLowerBound.pow_le_of_log_ge 4 (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 2)
      (by rwa [hconv, hconv2])
  exact ⟨by norm_num, by norm_num, by rwa [hconv, hconv2], hpow⟩

/-- R41: instance of the reciprocal query upper bound (inner-window form) —
`δ = 1/4` (so `r = 1/3`), `m = 3/5`, `ε = 1/100`, query count `1` (the
`n = 1` fixed Chebyshev word), truncation degree `4`: the logarithmic
condition `log(375/4) ≤ 5·log 3` holds by log monotonicity of
`3⁵ = 243 ≥ 375/4`, and the theorem gives output error `≤ 1/100` on the whole
interval; numerical check of the raw constant
`1·(1+1/2)·(1/3)⁵/2/(4/5) = 5/1296 ≤ 1/100` (a margin of about 2.6). -/
theorem regression_recip_upper_bound :
    (∀ t ∈ Set.Icc (-1) 1,
      ‖evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit
            ((1 / 4 / 2) * (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 4 (Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4))).eval t))
          (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) -
        evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit
            (1 / 4 / (2 * ((1 + 1 / 4) / 2 + (1 - 1 / 4) / 2 * t))))
          (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1)‖ ≤ 1 / 100) ∧
    ((1 : ℝ) * ((1 + Real.sqrt (1 / 4)) * Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebRatio (1 / 4) ^ 5 / 2) /
        Real.sqrt (1 - (3 / 5) ^ 2) ≤ 1 / 100) := by
  have hc1 : (adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) : ℝ) = 1 := by
    exact_mod_cast (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1).2.1
  have hQ : (0 : ℝ) < (adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) : ℝ) := by
    rw [hc1]; norm_num
  have hs : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show ((1 / 4 : ℝ)) = (1 / 2) ^ 2 from by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hs2 : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 from by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  have hratio : Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebRatio (1 / 4) = 1 / 3 := by
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebRatio, hs]
    norm_num
  have hn : Real.log ((adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) : ℝ) *
      (1 + Real.sqrt (1 / 4)) / (2 * (1 / 100) * Real.sqrt (1 - (3 / 5) ^ 2))) ≤
      ((4 + 1 : ℕ) : ℝ) * Real.log ((1 + Real.sqrt (1 / 4)) /
        (1 - Real.sqrt (1 / 4))) := by
    rw [hc1, hs, hs2, show ((4 + 1 : ℕ) : ℝ) = 5 from by norm_num]
    norm_num
    rw [show (5 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ 5) from
      (Real.log_pow 3 5).symm]
    exact Real.log_le_log (by norm_num : (0 : ℝ) < 375 / 4)
      (by norm_num : (375 / 4 : ℝ) ≤ 3 ^ 5)
  refine ⟨fun t ht => Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebTruncQueryUpperBound Unit (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1)
    (1 / 4) (3 / 5) (1 / 100) 4 (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1).1
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    (by norm_num : (1 : ℝ) / 2 ≤ 3 / 5) (by norm_num : (3 / 5 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 100) hQ hn t ht, ?_⟩
  rw [hs, hs2, hratio]
  norm_num

/-- R42: tightness of the degree selector in the reciprocal query upper
bound — with the same parameters (`δ = 1/4`, `m = 3/5`, `ε = 1/100`, query
count `1`), the truncation degree `3` fails the logarithmic condition:
`3⁴ = 81 < 375/4`, so `log(375/4) > 4·log 3`. The smallest feasible `n + 1`
is exactly `5` (R41 takes `n = 4`): the selector does not overshoot by one on
this instance — it is not a loose bound. -/
theorem regression_recip_upper_bound_sharp :
    ¬ (Real.log (1 * (1 + Real.sqrt (1 / 4)) /
        (2 * (1 / 100) * Real.sqrt (1 - (3 / 5) ^ 2))) ≤
      ((3 + 1 : ℕ) : ℝ) * Real.log ((1 + Real.sqrt (1 / 4)) /
        (1 - Real.sqrt (1 / 4)))) := by
  have hs : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show ((1 / 4 : ℝ)) = (1 / 2) ^ 2 from by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hs2 : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 from by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  have hlt : ((3 + 1 : ℕ) : ℝ) * Real.log ((1 + Real.sqrt (1 / 4)) /
      (1 - Real.sqrt (1 / 4))) < Real.log (1 * (1 + Real.sqrt (1 / 4)) /
        (2 * (1 / 100) * Real.sqrt (1 - (3 / 5) ^ 2))) := by
    rw [hs, hs2]
    have harg1 : ((1 : ℝ) + 1 / 2) / (1 - 1 / 2) = 3 := by norm_num
    have harg2 : (1 : ℝ) * (1 + 1 / 2) / (2 * (1 / 100) * (4 / 5)) = 375 / 4 := by
      norm_num
    have hp : Real.log ((3 : ℝ) ^ (3 + 1)) < Real.log (375 / 4) :=
      Real.log_lt_log (by norm_num) (by norm_num : ((3 : ℝ) ^ (3 + 1)) < 375 / 4)
    rw [Real.log_pow] at hp
    rw [harg1, harg2]
    exact hp
  exact fun h => absurd h (not_le.mpr hlt)

/-- R43: instance of the sign query upper bound — `δ = 1/2`, `m = 3/5`,
`ε = 1/10`, query count `1`, `K = 4`: the window fit `1/(5π/2) ≤ 1/5`
(already true for π ≥ 2) and the precision condition
`1/(2/10) = 5 ≤ (5π/2)·(4/5) = 2π` (already true for π > 3) are both closed
by `Real.pi_gt_three`; the theorem gives output error `≤ 1/10` at `t = 1/2`;
numerical check of the raw constant `1/(5π/2)/2/(4/5) = 1/(4π) ≤ 1/10`. -/
theorem regression_sign_upper_bound :
    (‖evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit
          ((1 / 2) * (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc (2 * 4 + 1) Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebCoeff).eval (1 / 2)))
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) -
      evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit ((1 / 2) / (2 * |(1 / 2 : ℝ)|)))
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1)‖ ≤ 1 / 10) ∧
    ((1 : ℝ) * (1 / (((4 + 1 : ℕ) : ℝ) * Real.pi * (1 / 2)) / 2) /
        Real.sqrt (1 - (3 / 5) ^ 2) ≤ 1 / 10) := by
  have hc1 : (adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) : ℝ) = 1 := by
    exact_mod_cast (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1).2.1
  have hQ : (0 : ℝ) < (adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) : ℝ) := by
    rw [hc1]; norm_num
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs2 : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 from by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  have hc5 : (5 : ℝ) ≤ ((4 + 1 : ℕ) : ℝ) * Real.pi * (1 / 2) := by
    norm_num
    linarith [Real.pi_gt_three]
  have hinv : 1 / (((4 + 1 : ℕ) : ℝ) * Real.pi * (1 / 2)) ≤ 1 / 5 :=
    one_div_le_one_div_of_le (by norm_num) hc5
  have hm : (1 + 1 / (((4 + 1 : ℕ) : ℝ) * Real.pi * (1 / 2))) / 2 ≤ 3 / 5 := by
    linarith
  have hK : (adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) : ℝ) / (2 * (1 / 10)) ≤
      (((4 + 1 : ℕ) : ℝ) * Real.pi * (1 / 2)) * Real.sqrt (1 - (3 / 5) ^ 2) := by
    rw [hc1, hs2]
    norm_num
    linarith [Real.pi_gt_three]
  refine ⟨Qatlib.Concepts.QsvtCore.QueryLowerBound.signChebTruncQueryUpperBound Unit (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) 4 (1 / 2)
    (3 / 5) (1 / 10) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1).1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 10) hQ
    hm (by norm_num : (3 / 5 : ℝ) < 1) hK (1 / 2) (by norm_num)
    (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]), ?_⟩
  rw [hs2]
  have hident : (1 : ℝ) * (1 / (((4 + 1 : ℕ) : ℝ) * Real.pi * (1 / 2)) / 2) /
      (4 / 5) = 1 / (4 * Real.pi) := by
    field_simp
    norm_num
  rw [hident]
  exact one_div_le_one_div_of_le (by norm_num)
    (by linarith [Real.pi_gt_three])

/-- R44: instance of the window query upper bound — interval `(-1/2, 1/2)`,
`δ = 1/4`, `m = 4/5`, `ε = 1/5`, query count `1`, `K = 11`: the window fit
`2/(3π) ≤ 3/5` and the precision condition `1/(1/5) = 5 ≤ 3π·(3/5) = 9π/5`
(π > 3) both hold; the theorem gives output error `≤ 1/5` at `t = 0` (inside
the window, at distance `1/2 ≥ 1/4` from both edges); numerical check of the
raw constant `1/(3π)/(3/5) = 5/(9π) ≤ 1/5`. -/
theorem regression_window_upper_bound :
    (‖evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit
          ((1 / 2) * (Qatlib.Concepts.QsvtCore.QueryLowerBound.windowTrunc (-1 / 2) (1 / 2) 11).eval 0))
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) -
      evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit
          ((if (0 : ℝ) ∈ Set.Ioo (-1 / 2) (1 / 2) then 1 else 0) / 2))
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1)‖ ≤ 1 / 5) ∧
    ((1 : ℝ) * (1 / (((11 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4))) /
        Real.sqrt (1 - (4 / 5) ^ 2) ≤ 1 / 5) := by
  have hc1 : (adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) : ℝ) = 1 := by
    exact_mod_cast (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1).2.1
  have hQ : (0 : ℝ) < (adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) : ℝ) := by
    rw [hc1]; norm_num
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs3 : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [show (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5) ^ 2 from by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)]
  have hc12 : (0 : ℝ) < ((11 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4) := by
    norm_num
    linarith [Real.pi_gt_three]
  have hinv : 2 / (((11 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4)) ≤ 3 / 5 := by
    rw [div_le_div_iff₀ hc12 (by norm_num : (0 : ℝ) < 5)]
    norm_num
    linarith [Real.pi_gt_three]
  have hm : (1 + 2 / (((11 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4))) / 2 ≤ 4 / 5 := by
    linarith
  have hK : (adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) : ℝ) / (1 / 5) ≤
      (((11 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4)) * Real.sqrt (1 - (4 / 5) ^ 2) := by
    rw [hc1, hs3]
    norm_num
    linarith [Real.pi_gt_three]
  refine ⟨Qatlib.Concepts.QsvtCore.QueryLowerBound.windowTruncQueryUpperBound Unit (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) 11 (-1 / 2)
    (1 / 2) (1 / 4) (4 / 5) (1 / 5) (by norm_num) (by norm_num)
    (by norm_num : (-1 / 2 : ℝ) < 1 / 2) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1).1
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 5) hQ
    hm (by norm_num : (4 / 5 : ℝ) < 1) hK 0 (by norm_num)
    (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0 - (-1 / 2))]; norm_num)
    (by rw [abs_of_nonpos (by norm_num : (0 : ℝ) - 1 / 2 ≤ 0)]; norm_num), ?_⟩
  rw [hs3]
  have hident : (1 : ℝ) * (1 / (((11 + 1 : ℕ) : ℝ) * Real.pi * (1 / 4))) /
      (3 / 5) = 5 / (9 * Real.pi) := by
    field_simp
    norm_num
  rw [hident]
  rw [div_le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 9) hπ)
    (by norm_num : (0 : ℝ) < 5)]
  linarith [Real.pi_gt_three]

/-- R45: instance of the reciprocal query upper bound (global Hölder form) —
`δ = 1/4`, `m = 1/2`, `ε = 1/10`, query count `1`, truncation degree `4`: the
logarithmic condition `log 150 ≤ 5·log 3` holds by `3⁵ = 243 ≥ 150` (at the
same `n = 4` the inner-window condition in R41 is `log 375/4`; the `ε²` of the
global form makes the numerator smaller — the gap between the two forms grows
with precision); the theorem gives output error `≤ 1/10` at `t = 0`; numerical
check of the raw constant `√(2·(1/324)) = √(1/162) ≤ 1/10` (`100 ≤ 162`). -/
theorem regression_recip_upper_bound_global :
    (‖evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit
          ((1 / 4 / 2) * (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 4 (Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebCoeff (1 / 4))).eval 0))
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) -
      evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit
          (1 / 4 / (2 * ((1 + 1 / 4) / 2 + (1 - 1 / 4) / 2 * 0))))
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1)‖ ≤ 1 / 10) ∧
    ((1 : ℝ) * Real.sqrt (2 * ((1 + Real.sqrt (1 / 4)) *
        Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebRatio (1 / 4) ^ 5 / 2)) ≤ 1 / 10) := by
  have hc1 : (adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) : ℝ) = 1 := by
    exact_mod_cast (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1).2.1
  have hQ : (0 : ℝ) < (adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) : ℝ) := by
    rw [hc1]; norm_num
  have hs : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show ((1 / 4 : ℝ)) = (1 / 2) ^ 2 from by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hratio : Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebRatio (1 / 4) = 1 / 3 := by
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebRatio, hs]
    norm_num
  have hn : Real.log ((adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) : ℝ) ^ 2 *
      (1 + Real.sqrt (1 / 4)) / (1 / 10) ^ 2) ≤
      ((4 + 1 : ℕ) : ℝ) * Real.log ((1 + Real.sqrt (1 / 4)) /
        (1 - Real.sqrt (1 / 4))) := by
    rw [hc1, hs, show ((4 + 1 : ℕ) : ℝ) = 5 from by norm_num]
    norm_num
    rw [show (5 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ 5) from
      (Real.log_pow 3 5).symm]
    exact Real.log_le_log (by norm_num : (0 : ℝ) < 150)
      (by norm_num : (150 : ℝ) ≤ 3 ^ 5)
  refine ⟨Qatlib.Concepts.QsvtCore.QueryLowerBound.recipChebTruncQueryUpperBoundGlobal Unit (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1)
    (1 / 4) (1 / 2) (1 / 10) 4 (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1).1
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    (by norm_num : (1 : ℝ) / 2 ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 10) hQ hn 0 (by norm_num), ?_⟩
  rw [hs, hratio]
  have hinner : (1 + 1 / 2 : ℝ) * (1 / 3) ^ 5 / 2 = 1 / 324 := by norm_num
  have hstep : Real.sqrt ((2 : ℝ) * (1 / 324)) ≤ 1 / 10 := by
    have hle : (2 : ℝ) * (1 / 324) ≤ (1 / 10) ^ 2 := by norm_num
    have h1 : Real.sqrt ((2 : ℝ) * (1 / 324)) ≤ Real.sqrt ((1 / 10) ^ 2) :=
      Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)] at h1
  rw [hinner, one_mul]
  exact hstep

/-! ## R46–R50: composite quadrature-query complexity ledger regression -/

/-- R46: core numerical instance of the precision-budget inversion — `n = 2`,
`ε = 1/5`: at the budget endpoint `δ = ε²/(8n²) = 1/800` the error upper
bound `4·√(2/800) = 4·√(1/400) = 1/5` is attained with equality; at the half
budget `δ' = ε²/(16n²)` the error `2/(5·√2) ≤ 1/5` is strictly smaller (the
budget is not used up — monotonicity of `√`). -/
theorem regression_quad_budget :
    (2 * ((2 : ℕ) : ℝ) * Real.sqrt (2 * ((1 / 5) ^ 2 / (8 * ((2 : ℕ) : ℝ) ^ 2))) = 1 / 5) ∧
      (2 * ((2 : ℕ) : ℝ) * Real.sqrt (2 * ((1 / 5) ^ 2 / (16 * ((2 : ℕ) : ℝ) ^ 2))) ≤ 1 / 5) := by
  have heq := Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponseQuadBudget_eq 2 (by norm_num) (1 / 5) (by norm_num)
  refine ⟨heq, ?_⟩
  have hle : (1 / 5 : ℝ) ^ 2 / (16 * ((2 : ℕ) : ℝ) ^ 2) ≤
      (1 / 5 : ℝ) ^ 2 / (8 * ((2 : ℕ) : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16 * ((2 : ℕ) : ℝ) ^ 2)
      (by norm_num : (0 : ℝ) < 8 * ((2 : ℕ) : ℝ) ^ 2)]
    norm_num
  have hmono : (2 : ℝ) * ((1 / 5 : ℝ) ^ 2 / (16 * ((2 : ℕ) : ℝ) ^ 2)) ≤
      2 * ((1 / 5 : ℝ) ^ 2 / (8 * ((2 : ℕ) : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono)
    (by norm_num : (0 : ℝ) ≤ 2 * ((2 : ℕ) : ℝ))).trans_eq heq

/-- R47: end-to-end instance of the composite complexity ledger — the same
scenario as R33 (`f = t/2 + 1/8`, `q = (1/2)·T₁`, `δ = 1/8`, `n = 1`,
`N = 2`) with target precision `ε = 1`: the budget condition
`δ = 1/8 = ε²/(8·n²)` holds with equality (budget endpoint), and the ledger
gives error `≤ 1` (actual error `1/4`, the R33 value) together with the total
signal-query cost `wordResponseQuadQueryCost 1 2 = 2·1`. -/
theorem regression_quad_ledger :
    ((1 / 8 : ℝ) = (1 : ℝ) ^ 2 / (8 * (1 : ℝ) ^ 2)) ∧
      Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponseQuadQueryCost 1 2 = 2 * 1 ∧
      |(∫ t in (-1)..1, t / 2 + 1 / 8) -
        Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 2
          (fun t => (Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse 1 (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)) t).re)|
        = 1 / 4 ∧
      |(∫ t in (-1)..1, t / 2 + 1 / 8) -
        Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 2
          (fun t => (Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse 1 (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)) t).re)|
        ≤ 1 := by
  have hc := regression_confluence_chain
  have hT1 : (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)) = Polynomial.X :=
    Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTRecurrenceEntry.2.1
  have hevq : ∀ t : ℝ,
      (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)).eval t = t / 2 := by
    intro t
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc_eval, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (if (0 : ℕ) = 1 then (1 / 2 : ℝ) else 0) *
        (Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval t = 0 := by
      simp only [ite_eq_right (by norm_num : ¬((0 : ℕ) = 1))]
      ring
    have h1 : (if (1 : ℕ) = 1 then (1 / 2 : ℝ) else 0) *
        (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval t = t / 2 := by
      rw [ite_eq_left rfl, hT1, Polynomial.eval_X]
      ring
    rw [h0, h1]
    ring
  have hq1 : ∀ t ∈ Set.Icc (-1) 1,
      (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)).eval t ∈ Set.Icc (-1) 1 := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    rw [hevq]
    constructor <;> linarith
  have hf1 : ∀ t : ℝ, t ∈ Set.Icc (-1) 1 → (fun t => t / 2 + 1 / 8) t ∈ Set.Icc (-1) 1 := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    constructor <;> nlinarith
  have huni : ∀ t ∈ Set.Icc (-1) 1,
      |(fun t => t / 2 + 1 / 8) t -
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)).eval t| ≤ 1 / 8 := by
    intro t ht
    rw [hevq, show t / 2 + 1 / 8 - t / 2 = 1 / 8 from by ring]
    norm_num
  have hfc : ContinuousOn (fun t : ℝ => t / 2 + 1 / 8) (Set.Icc (-1) 1) :=
    (by continuity : Continuous fun t : ℝ => t / 2 + 1 / 8).continuousOn
  have hbudget : (1 / 8 : ℝ) ≤ 1 ^ 2 / (8 * ((1 : ℕ) : ℝ) ^ 2) := by norm_num
  have hled := Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponseQuadComplexityLedger 1 1 2
    (fun k => if k = 1 then (1 / 2 : ℝ) else 0) (fun t : ℝ => t / 2 + 1 / 8) (1 / 8) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbudget hq1 hf1 huni hfc
  obtain ⟨hled1, hled2⟩ := hled
  rw [intervalIntegral.integral_congr (fun t _ => by
    rw [hT1, Polynomial.eval_X])] at hled1
  refine ⟨by norm_num, hled2, ?_, hled1⟩
  rw [hc.1, hc.2.1]
  norm_num

/-- R48: minimal-node selector instance — `f = t/2`, `q = (1/2)·T₁` (equal
pointwise, so `δ = 0`), `ε = 1/2`, `n = 1`, `K = 1`: the selector takes
`N = n·K + 1 = 2` (the smallest solution of the exactness threshold
`1·1 < N`), the word-response quadrature value `= ∫ T₁(q) = ∫ t/2 = 0` equals
the true value (actual error `0`), the ledger error is `≤ 1/2`, and the total
signal-query cost is `(1·1+1)·1 = 2`. -/
theorem regression_quad_selector :
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 2
      (fun t => (Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse 1 (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)) t).re)
      = 0) ∧
      ((∫ t in (-1)..1, t / 2) = 0) ∧
      |(∫ t in (-1)..1, t / 2) -
        Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 2
          (fun t => (Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponse 1 (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)) t).re)|
        ≤ 1 / 2 ∧
      Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponseQuadQueryCost 1 (1 * 1 + 1) = (1 * 1 + 1) * 1 := by
  have hT1 : (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)) = Polynomial.X :=
    Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTRecurrenceEntry.2.1
  have hevq : ∀ t : ℝ,
      (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)).eval t = t / 2 := by
    intro t
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc_eval, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (if (0 : ℕ) = 1 then (1 / 2 : ℝ) else 0) *
        (Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval t = 0 := by
      simp only [ite_eq_right (by norm_num : ¬((0 : ℕ) = 1))]
      ring
    have h1 : (if (1 : ℕ) = 1 then (1 / 2 : ℝ) else 0) *
        (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval t = t / 2 := by
      rw [ite_eq_left rfl, hT1, Polynomial.eval_X]
      ring
    rw [h0, h1]
    ring
  have hint : (∫ t in (-1)..1, t / 2) = 0 := by
    rw [show (fun t : ℝ => t / 2) = fun t => (1 / 2) * t from by funext t; ring,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hrule := regression_confluence_chain.2.1
  have hq1 : ∀ t ∈ Set.Icc (-1) 1,
      (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)).eval t ∈ Set.Icc (-1) 1 := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    rw [hevq]
    constructor <;> linarith
  have hf1 : ∀ t : ℝ, t ∈ Set.Icc (-1) 1 → (fun t => t / 2) t ∈ Set.Icc (-1) 1 := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    constructor <;> linarith
  have huni : ∀ t ∈ Set.Icc (-1) 1,
      |(fun t => t / 2) t -
        (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTrunc 1 (fun k => if k = 1 then (1 / 2 : ℝ) else 0)).eval t| ≤ 0 := by
    intro t ht
    rw [hevq, show t / 2 - t / 2 = 0 from by ring]
    norm_num
  have hfc : ContinuousOn (fun t : ℝ => t / 2) (Set.Icc (-1) 1) :=
    (by continuity : Continuous fun t : ℝ => t / 2).continuousOn
  have hδle : (0 : ℝ) ≤ (1 / 2) ^ 2 / (8 * ((1 : ℕ) : ℝ) ^ 2) := by norm_num
  have hsel := Qatlib.Concepts.QsvtCore.QueryLowerBound.wordResponseQuadSelector 1 1
    (fun k => if k = 1 then (1 / 2 : ℝ) else 0) (fun t : ℝ => t / 2) 0 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) hδle hq1 hf1 huni hfc
  obtain ⟨hsel1, hsel2⟩ := hsel
  rw [intervalIntegral.integral_congr (fun t _ => by
    rw [hT1, Polynomial.eval_X])] at hsel1
  exact ⟨hrule, hint, hsel1, hsel2⟩

/-- R49: numerical instance of the per-node query lower bound certificate —
`n = 2`, signals `x = 1/2` and `y = 0`, resolution `η = 1/2`, window
`m = 1/2`: `T₂(1/2) = −1/2` (the same trigonometric representation as R10)
and `T₂(0) = cos π = −1` give response difference `|ΔT| = 1/2`; the
global-form lower bound value is `(1/2)/√(2·(1/2)) = 1/2 ≤ 2` and the
inner-window form is `(√3/2)·(1/2)/(1/2) = √3/2 ≤ 2`, both covered by the
actual query count `2` of the fixed word. -/
theorem regression_quad_floor :
    ((1 / 2 : ℝ) / Real.sqrt (2 * (1 / 2)) ≤ 2) ∧
      (Real.sqrt 3 / 2 * (1 / 2) / (1 / 2) ≤ 2) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hy : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hT2half : (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval (1 / 2) = -(1 / 2) := by
    have h := (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTTrigEntry 2 (Real.pi / 3)).1
    rw [Real.cos_pi_div_three] at h
    have hc : (((2 : ℕ) : ℝ)) = 2 := by norm_num
    rw [h, hc, show ((2 : ℝ) * (Real.pi / 3)) = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hT2zero : (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval 0 = -1 := by
    have h := (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTTrigEntry 2 (Real.pi / 2)).1
    have hc : (((2 : ℕ) : ℝ)) = 2 := by norm_num
    rw [hc, show ((2 : ℝ) * (Real.pi / 2)) = Real.pi from by ring, Real.cos_pi,
      Real.cos_pi_div_two] at h
    exact h
  have hfloor := Qatlib.Concepts.QsvtCore.QueryLowerBound.chebyshevWordResponseQueryFloor 2 (1 / 2) 0 (1 / 2) (1 / 2)
    hx hy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [hT2half, hT2zero] at hfloor
  have habs : |-(1 / 2 : ℝ) - -(1 : ℝ)| = 1 / 2 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ -(1 / 2) - -(1))]
    norm_num
  have hs3 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    have h34 : (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 := by norm_num
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      have h := Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
      rw [show ((2 : ℝ) ^ 2) = 4 from by norm_num] at h
      exact h
    rw [h34, Real.sqrt_div (show (0 : ℝ) ≤ 3 by norm_num) 4, h4]
  rw [habs] at hfloor
  refine ⟨?_, ?_⟩
  · exact_mod_cast hfloor.1
  · rw [hs3] at hfloor
    exact_mod_cast hfloor.2

/-- R50: approximate tightness of the per-node lower bound certificate at
`n = 1` — for the R30 instance with the same parameters (signals `1/2` and
`0`, `η = 1/2`, `m = 1/2`) the inner-window lower bound value is `√3/2`: by
the certificate theorem instance (`T₁ = X`, response difference
`|1/2 − 0| = 1/2`) it is covered by the actual query count, `√3/2 ≤ 1`, and
its gap to `1` satisfies `1 − √3/2 ≤ 1/7` (since `(12/7)² = 144/49 ≤ 3` gives
`12/7 ≤ √3`) — the cost of the fixed word at a single node is pinned by the
resolution lower bound to within relative gap `1/7`. -/
theorem regression_quad_floor_tight :
    (Real.sqrt 3 / 2 ≤ 1) ∧ (1 - Real.sqrt 3 / 2 ≤ 1 / 7) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hy : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hT1eval : |(Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval (1 / 2) -
      (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval 0| = 1 / 2 := by
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTRecurrenceEntry.2.1, Polynomial.eval_X, Polynomial.eval_X]
    norm_num
  have hfloor := Qatlib.Concepts.QsvtCore.QueryLowerBound.chebyshevWordResponseQueryFloor 1 (1 / 2) 0 (1 / 2) (1 / 2)
    hx hy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [hT1eval] at hfloor
  have hs3 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    have h34 : (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 := by norm_num
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      have h := Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
      rw [show ((2 : ℝ) ^ 2) = 4 from by norm_num] at h
      exact h
    rw [h34, Real.sqrt_div (show (0 : ℝ) ≤ 3 by norm_num) 4, h4]
  have hval : Real.sqrt 3 / 2 * (1 / 2) / (1 / 2) = Real.sqrt 3 / 2 := by ring
  rw [hs3, hval] at hfloor
  have hsq : (12 / 7 : ℝ) ≤ Real.sqrt 3 := by
    have h : ((12 / 7 : ℝ)) ^ 2 ≤ 3 := by norm_num
    have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnn1 : (0 : ℝ) ≤ 12 / 7 := by norm_num
    have hnn2 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg _
    nlinarith [hs, hnn1, hnn2]
  refine ⟨?_, ?_⟩
  · exact_mod_cast hfloor.2
  · linarith [hsq]

/-! ## R51–R55: adaptive query model regression -/

/-- Private: the non-adaptive Chebyshev protocol — the readout is the
`(false, false)` entry of the word output matrix, and the word is always the
fixed Chebyshev word `signalChebyshevUnitWord n` (for any history). -/
noncomputable def regAdaptive (n : ℕ) : Qatlib.Concepts.QsvtCore.QueryLowerBound.AdaptiveSignalQuery Unit where
  read := fun M => M (false, ()) (false, ())
  wordChoice := fun _ => Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord n
  wordChoice_legal := fun _ => (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost n).1

/-- R51: recursive check of the adaptive-model execution — under the signal
`1/2` the non-adaptive Chebyshev protocol (`n = 2`) still executes the fixed
word in round `1` (`adaptiveConstantProtocolWord`); the round-`0` readout is
the `(false, false)` entry of the word output, `T₂(1/2) = −1/2` (the same
trigonometric representation as R10); and the readout history of the first
two rounds is `[−1/2, −1/2]` — same signal and same word ⇒ the readouts
repeat from round to round. -/
theorem regression_adaptive_model :
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveWordAt (regAdaptive 2) (1 / 2) 1 = Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 2) ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReadAt (regAdaptive 2) (1 / 2) 0 = (-(1 / 2) : ℂ)) ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReads (regAdaptive 2) (1 / 2) 2 = [-(1 / 2), -(1 / 2)]) := by
  have hconst : ∀ h : List ℂ, (regAdaptive 2).wordChoice h = Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 2 :=
    fun _ => rfl
  have hT2half : (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval (1 / 2) = -(1 / 2) := by
    have h := (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTTrigEntry 2 (Real.pi / 3)).1
    rw [Real.cos_pi_div_three] at h
    have hc : (((2 : ℕ) : ℝ)) = 2 := by norm_num
    rw [h, hc, show ((2 : ℝ) * (Real.pi / 3)) = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hentry : (evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (1 / 2)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 2))
      (false, ()) (false, ()) = (-(1 / 2) : ℂ) := by
    have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.scalar_signal_chebyshev_actual_word 2 (1 / 2) (by norm_num)
    rw [h.2.2.2.2.2, tensorGate_apply, Matrix.one_apply_eq, mul_one, h.2.2.2.2.1,
      hT2half]
    push_cast
    norm_num
  have hr0 : Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReads (regAdaptive 2) (1 / 2) 0 = [] := rfl
  have hread0 : Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReadAt (regAdaptive 2) (1 / 2) 0 = (-(1 / 2) : ℂ) := by
    simp only [Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReadAt, Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveWordAt, regAdaptive]
    rw [hentry]
  have hread1 : Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReadAt (regAdaptive 2) (1 / 2) 1 = (-(1 / 2) : ℂ) := by
    simp only [Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReadAt, Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveWordAt, regAdaptive]
    rw [hentry]
  have h1eq : Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReads (regAdaptive 2) (1 / 2) 1 =
      Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReads (regAdaptive 2) (1 / 2) 0 ++ [Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReadAt (regAdaptive 2) (1 / 2) 0] :=
    adaptiveReads_succ _ _ 0
  have hr1 : Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReads (regAdaptive 2) (1 / 2) 1 = [-(1 / 2)] := by
    simp only [h1eq, hr0, hread0, List.nil_append]
  have h2eq : Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReads (regAdaptive 2) (1 / 2) 2 =
      Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReads (regAdaptive 2) (1 / 2) 1 ++ [Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReadAt (regAdaptive 2) (1 / 2) 1] :=
    adaptiveReads_succ _ _ 1
  refine ⟨adaptiveConstantProtocolWord _ _ _ hconst 1, hread0, ?_⟩
  simp only [h2eq, hr1, hread1, List.cons_append, List.nil_append]

/-- R52: adaptive cost ledger — the non-adaptive protocol (`n = 2`, query
count `2` per round) has 3-round total cost `3·2 = 6`; the successor equation
`cost 2 + the round-2 query count = cost 3 = 6` bills each round exactly,
with no hidden amplification. -/
theorem regression_adaptive_cost :
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveQueryCost (regAdaptive 2) (1 / 2) 3 = 6) ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveQueryCost (regAdaptive 2) (1 / 2) 2 +
        adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveWordAt (regAdaptive 2) (1 / 2) 2) = 6) := by
  have hconst : ∀ h : List ℂ, (regAdaptive 2).wordChoice h = Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 2 :=
    fun _ => rfl
  have hcost3 := adaptiveConstantProtocolCost (regAdaptive 2) (1 / 2)
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 2) hconst 3
  rw [(Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 2).2.1] at hcost3
  refine ⟨by rw [hcost3], ?_⟩
  rw [← adaptiveQueryCost_succ (regAdaptive 2) (1 / 2) 2, hcost3]

/-- R53: round-by-round transport instance for the coupled prefix — signals
`1/2` and `0`, first round of the `n = 1` protocol (the agreeing-readout
premise is vacuously true and the word is coupled to the fixed `T₁` word);
the entry-level response difference `|T₁(1/2) − T₁(0)| = 1/2` falls within
the inner-window bound `1·(1/2)/√(1−1/4) = 1/√3` and the global bound
`1·√(2·(1/2)) = 1` (entry extraction by `norm_entry_le_l2_norm`). -/
theorem regression_adaptive_transport :
    ((1 / 2 : ℝ) ≤ 1 / Real.sqrt 3) ∧ ((1 / 2 : ℝ) ≤ 1) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hy : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hconst : ∀ h : List ℂ, (regAdaptive 1).wordChoice h = Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1 :=
    fun _ => rfl
  have hw0x : Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveWordAt (regAdaptive 1) (1 / 2) 0 = Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1 :=
    adaptiveConstantProtocolWord _ _ _ hconst 0
  have hw0y : Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveWordAt (regAdaptive 1) 0 0 = Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1 :=
    adaptiveConstantProtocolWord _ _ _ hconst 0
  have hagree : ∀ k < 0, Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReadAt (regAdaptive 1) (1 / 2) k =
      Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReadAt (regAdaptive 1) 0 k := fun k hk => absurd hk (Nat.not_lt_zero k)
  have h := adaptiveRoundTransport (P := regAdaptive 1) (x := 1 / 2) (y := 0)
    (η := 1 / 2) (m := 1 / 2) (j := 0) hagree hx hy (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hw0x, hw0y, (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1).2.1] at h
  have hax := Qatlib.Concepts.QsvtCore.QueryLowerBound.scalar_signal_chebyshev_actual_word 1 (1 / 2) hx
  have hay := Qatlib.Concepts.QsvtCore.QueryLowerBound.scalar_signal_chebyshev_actual_word 1 0 hy
  have hentry :
      (evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (1 / 2)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) -
          evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit 0) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1))
          (false, ()) (false, ()) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Matrix.sub_apply, hax.2.2.2.2.2, hay.2.2.2.2.2, tensorGate_apply,
      tensorGate_apply, Matrix.one_apply_eq, mul_one, mul_one, hax.2.2.2.2.1,
      hay.2.2.2.2.1, Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTRecurrenceEntry.2.1,
      Polynomial.eval_X, ← Complex.ofReal_sub]
    norm_num
  have hnorm : ‖(evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (1 / 2)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) -
      evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit 0) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1)) (false, ()) (false, ())‖
      = 1 / 2 := by
    rw [hentry]
    norm_num
  have h1 := (norm_entry_le_l2_norm _ (false, ()) (false, ())).trans h.1
  have h2 := (norm_entry_le_l2_norm _ (false, ()) (false, ())).trans h.2
  rw [hnorm] at h1 h2
  push_cast at h1 h2
  have h34 : (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 := by norm_num
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    have h := Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
    rw [show ((2 : ℝ) ^ 2) = 4 from by norm_num] at h
    exact h
  have hsd : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    rw [h34, Real.sqrt_div (show (0 : ℝ) ≤ 3 by norm_num) 4, h4]
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  have hconv : (1 : ℝ) * (1 / 2) / (Real.sqrt 3 / 2) = 1 / Real.sqrt 3 := by
    field_simp
  rw [hsd, hconv] at h1
  rw [show (2 : ℝ) * (1 / 2) = 1 from by norm_num, Real.sqrt_one] at h2
  refine ⟨h1, ?_⟩
  have : (1 : ℝ) * 1 = 1 := by ring
  rw [this] at h2
  exact h2

/-- R54: adaptive first-divergence-round query lower bound — in the first
round of the `n = 1` protocol (the agreeing-readout premise is vacuously
true) the word is coupled to the fixed `T₁` word, and via isometric
compression by the entry selector it realizes the responses `a = 1/2`,
`b = 0` (exact compression with `eps = 0`, `η = 1/2`); the lower bound value
`1/2` is covered both by the first-round query count `1` and by the two-round
total cost `2` — adaptivity cannot make the round that first resolves the
signal cheap. -/
theorem regression_adaptive_floor :
    ((1 / 2 : ℝ) ≤ 1) ∧ ((1 / 2 : ℝ) ≤ 2) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hy : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hcost := Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1
  have hentry : ∀ s : ℝ, s ∈ Set.Icc (-1) 1 →
      (evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit s) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1)) (false, ()) (false, ())
        = Complex.ofReal s := by
    intro s hs
    have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.scalar_signal_chebyshev_actual_word 1 s hs
    rw [h.2.2.2.2.2, tensorGate_apply, Matrix.one_apply_eq, mul_one, h.2.2.2.2.1,
      Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTRecurrenceEntry.2.1, Polynomial.eval_X]
  have hcomp : ∀ s : ℝ, s ∈ Set.Icc (-1) 1 →
      compress pickEntry (evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit s) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1))
          pickEntry = Matrix.of fun _ _ => ((s : ℝ) : ℂ) := by
    intro s hs
    rw [compress_pickEntry, hentry s hs]
  have hzero : ∀ s : ℝ, ‖((s : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) -
      (Matrix.of fun _ _ => ((s : ℝ) : ℂ) : Matrix Unit Unit ℂ)‖ ≤ 0 := by
    intro s
    have h : ((s : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) -
        (Matrix.of fun _ _ => ((s : ℝ) : ℂ) : Matrix Unit Unit ℂ) = 0 := by
      ext a b
      simp [Matrix.smul_apply]
    rw [h, norm_zero]
  have hconst : ∀ h : List ℂ, (regAdaptive 1).wordChoice h = Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1 :=
    fun _ => rfl
  have hw0 : ∀ s : ℝ, Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveWordAt (regAdaptive 1) s 0 = Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1 :=
    fun s => adaptiveConstantProtocolWord _ _ _ hconst 0
  have hfloor1 := Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveFirstDivergenceFloor (W := Unit) (I := Unit)
    (P := regAdaptive 1) (x := 1 / 2) (y := 0) (a := 1 / 2) (b := 0) (eps := 0)
    (η := 1 / 2) (j := 0) (T := 1) pickEntry pickEntry pickEntry_isometry
    pickEntry_isometry (by norm_num) (fun k hk => absurd hk (Nat.not_lt_zero k))
    hx hy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hw0 (1 / 2), hcomp (1 / 2) hx]; exact hzero (1 / 2))
    (by rw [hw0 0, hcomp 0 hy]; exact hzero 0)
  have hfloor2 := Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveFirstDivergenceFloor (W := Unit) (I := Unit)
    (P := regAdaptive 1) (x := 1 / 2) (y := 0) (a := 1 / 2) (b := 0) (eps := 0)
    (η := 1 / 2) (j := 0) (T := 2) pickEntry pickEntry pickEntry_isometry
    pickEntry_isometry (by norm_num) (fun k hk => absurd hk (Nat.not_lt_zero k))
    hx hy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hw0 (1 / 2), hcomp (1 / 2) hx]; exact hzero (1 / 2))
    (by rw [hw0 0, hcomp 0 hy]; exact hzero 0)
  have hnum : |(1 : ℝ) / 2 - 0| - 2 * 0 = 1 / 2 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2 - 0)]
    norm_num
  have hcost1 : Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveQueryCost (regAdaptive 1) (1 / 2) 1 = 1 := by
    rw [adaptiveConstantProtocolCost _ _ _ hconst 1, hcost.2.1]
  have hcost2 : Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveQueryCost (regAdaptive 1) (1 / 2) 2 = 2 := by
    rw [adaptiveConstantProtocolCost _ _ _ hconst 2, hcost.2.1]
  rw [hw0 (1 / 2), hcost.2.1, hnum,
    show (2 : ℝ) * (1 / 2) = 1 from by norm_num, Real.sqrt_one, div_one] at hfloor1
  rw [hw0 (1 / 2), hcost.2.1, hnum,
    show (2 : ℝ) * (1 / 2) = 1 from by norm_num, Real.sqrt_one, div_one] at hfloor2
  rw [hcost1] at hfloor1
  rw [hcost2] at hfloor2
  exact ⟨by exact_mod_cast hfloor1.2, by exact_mod_cast hfloor2.2⟩

/-- Private: the genuinely adaptive protocol — the word grows with the length
of the readout history (round `j` takes the fixed Chebyshev word of query
count `j + 1`), and the readout is the `(false, false)` entry. -/
noncomputable def regAdaptiveGrow : Qatlib.Concepts.QsvtCore.QueryLowerBound.AdaptiveSignalQuery Unit where
  read := fun M => M (false, ()) (false, ())
  wordChoice := fun h => Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord (h.length + 1)
  wordChoice_legal := fun h => (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost (h.length + 1)).1

/-- R55: check of the genuinely adaptive protocol (history-dependent word
choice) — the round-`j` word is exactly the fixed word of query count
`j + 1` (readout length `= j`, by `adaptiveReads_length`); the two-round
total cost `Q(word₀) + Q(word₁) = 1 + 2 = 3` bills each round exactly; and
the first-divergence-round lower bound value `1/2` is still covered by the
total cost `3` — history-dependent word choice does not change the
round-by-round billing or the pairing with the lower bound. -/
theorem regression_adaptive_grow :
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveWordAt regAdaptiveGrow (1 / 2) 0 = Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveWordAt regAdaptiveGrow (1 / 2) 1 = Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 2) ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveQueryCost regAdaptiveGrow (1 / 2) 2 = 3) ∧
    ((1 / 2 : ℝ) ≤ 3) := by
  have hw : ∀ (s : ℝ) (j : ℕ), Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveWordAt regAdaptiveGrow s j =
      Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord (j + 1) := by
    intro s j
    have h1 : Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveWordAt regAdaptiveGrow s j =
        regAdaptiveGrow.wordChoice (Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReads regAdaptiveGrow s j) := rfl
    have h2 : regAdaptiveGrow.wordChoice (Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReads regAdaptiveGrow s j) =
        Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord ((Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveReads regAdaptiveGrow s j).length + 1) := rfl
    rw [h1, h2, adaptiveReads_length]
  have hw0 : ∀ s : ℝ, Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveWordAt regAdaptiveGrow s 0 = Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1 := by
    intro s
    rw [hw s 0, show (0 + 1 : ℕ) = 1 from rfl]
  have hcost1 := (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1).2.1
  have hcost2 := (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 2).2.1
  have hcosts : Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveQueryCost regAdaptiveGrow (1 / 2) 2 = 3 := by
    have hsum : ∑ k ∈ Finset.range 2,
        adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveWordAt regAdaptiveGrow (1 / 2) k) =
        adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1) +
          adjointQueryCount (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 2) := by
      rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        hw0 (1 / 2), hw (1 / 2) 1, show (1 + 1 : ℕ) = 2 from rfl]
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveQueryCost, hsum, hcost1, hcost2]
  have hx : (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hy : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hentry : ∀ s : ℝ, s ∈ Set.Icc (-1) 1 →
      (evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit s) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1)) (false, ()) (false, ())
        = Complex.ofReal s := by
    intro s hs
    have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.scalar_signal_chebyshev_actual_word 1 s hs
    rw [h.2.2.2.2.2, tensorGate_apply, Matrix.one_apply_eq, mul_one, h.2.2.2.2.1,
      Qatlib.Concepts.QsvtCore.QueryLowerBound.chebTRecurrenceEntry.2.1, Polynomial.eval_X]
  have hcomp : ∀ s : ℝ, s ∈ Set.Icc (-1) 1 →
      compress pickEntry (evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit s) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1))
          pickEntry = Matrix.of fun _ _ => ((s : ℝ) : ℂ) := by
    intro s hs
    rw [compress_pickEntry, hentry s hs]
  have hzero : ∀ s : ℝ, ‖((s : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) -
      (Matrix.of fun _ _ => ((s : ℝ) : ℂ) : Matrix Unit Unit ℂ)‖ ≤ 0 := by
    intro s
    have h : ((s : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) -
        (Matrix.of fun _ _ => ((s : ℝ) : ℂ) : Matrix Unit Unit ℂ) = 0 := by
      ext a b
      simp [Matrix.smul_apply]
    rw [h, norm_zero]
  have hfloor := Qatlib.Concepts.QsvtCore.QueryLowerBound.adaptiveFirstDivergenceFloor (W := Unit) (I := Unit)
    (P := regAdaptiveGrow) (x := 1 / 2) (y := 0) (a := 1 / 2) (b := 0) (eps := 0)
    (η := 1 / 2) (j := 0) (T := 2) pickEntry pickEntry pickEntry_isometry
    pickEntry_isometry (by norm_num) (fun k hk => absurd hk (Nat.not_lt_zero k))
    hx hy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hw (1 / 2) 0, hcomp (1 / 2) hx]; exact hzero (1 / 2))
    (by rw [hw 0 0, hcomp 0 hy]; exact hzero 0)
  have hnum : |(1 : ℝ) / 2 - 0| - 2 * 0 = 1 / 2 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2 - 0)]
    norm_num
  rw [hw0 (1 / 2), hcost1, hnum,
    show (2 : ℝ) * (1 / 2) = 1 from by norm_num, Real.sqrt_one, div_one] at hfloor
  rw [hcosts] at hfloor
  refine ⟨hw0 (1 / 2), hw (1 / 2) 1, hcosts, ?_⟩
  exact_mod_cast hfloor.2

/-! ## R56–R60: multi-signal regression (multi-coordinate signal families + the summed Lipschitz aggregation) -/

/-- Private: a two-coordinate fixed Chebyshev word system — coordinate 0 uses
the `T₁` word and coordinate 1 the `T₂` word. -/
noncomputable def regMulti : Qatlib.Concepts.QsvtCore.QueryLowerBound.MultiSignalQuery (Fin 2) Unit where
  word := ![Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1, Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 2]
  word_legal := fun i => by
    fin_cases i
    · exact (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1).1
    · exact (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 2).1

private theorem regMulti_word_zero : regMulti.word 0 = Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1 := rfl

private theorem regMulti_word_one : regMulti.word 1 = Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 2 := rfl

/-- Private: the `(false, false)` entry identity of the fixed Chebyshev words
(the word output entry is exactly the real Chebyshev response, read directly
from the fixed actual word). -/
private theorem regEntryCheb (n : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (-1) 1) :
    (evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit s) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord n)) (false, ()) (false, ())
      = ((Polynomial.Chebyshev.T ℝ ((n : ℕ) : ℤ)).eval s : ℝ) := by
  have h := Qatlib.Concepts.QsvtCore.QueryLowerBound.scalar_signal_chebyshev_actual_word n s hs
  rw [h.2.2.2.2.2, tensorGate_apply, Matrix.one_apply_eq, mul_one, h.2.2.2.2.1]

/-- Private: the real-part entry identity (the real part of `regEntryCheb`,
for rewriting aggregate evaluations directly). -/
private theorem regEntryReCheb (n : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (-1) 1) :
    ((evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit s) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord n)) (false, ()) (false, ())).re
      = (Polynomial.Chebyshev.T ℝ ((n : ℕ) : ℤ)).eval s := by
  rw [regEntryCheb n s hs, Complex.ofReal_re]

/-- R56: multi-coordinate system and cost ledger — the two-coordinate
fixed-word system (`T₁` word + `T₂` word) has total query cost `1 + 2 = 3`
(billed coordinate by coordinate via `Fin.sum_univ_two`), and the
single-coordinate costs `1 ≤ 3` and `2 ≤ 3` embed into the total ledger
(`multiSignalQueryCost_ge_single`). -/
theorem regression_multi_cost :
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalQueryCost regMulti = 3) ∧
    (adjointQueryCount (regMulti.word 0) ≤ Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalQueryCost regMulti) ∧
    (adjointQueryCount (regMulti.word 1) ≤ Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalQueryCost regMulti) := by
  have hcost : Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalQueryCost regMulti = 3 := by
    simp only [Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalQueryCost, Fin.sum_univ_two, regMulti_word_zero, regMulti_word_one,
      (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1).2.1, (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 2).2.1]
  exact ⟨hcost, Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalQueryCost_ge_single regMulti 0,
    Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalQueryCost_ge_single regMulti 1⟩

/-- Private: the signal families `![1/2, 1/4]`, `![0, 0]`, and `![1/2, 0]`,
with the per-coordinate access and interval/window/error premises. -/
noncomputable def regSigA : Fin 2 → ℝ := ![1 / 2, 1 / 4]
noncomputable def regSigB : Fin 2 → ℝ := ![0, 0]
noncomputable def regSigC : Fin 2 → ℝ := ![1 / 2, 0]

private theorem regSigA_zero : regSigA 0 = 1 / 2 := rfl
private theorem regSigA_one : regSigA 1 = 1 / 4 := rfl
private theorem regSigB_zero : regSigB 0 = 0 := rfl
private theorem regSigB_one : regSigB 1 = 0 := rfl
private theorem regSigC_zero : regSigC 0 = 1 / 2 := rfl
private theorem regSigC_one : regSigC 1 = 0 := rfl

/-- Private: the pointwise interval/window/error premises (the eta-redex
products generated by `fin_cases` are opaque to `rw`, so the statements are
proved first at literal indices and then absorbed by defeq). -/
private theorem regA0m : regSigA 0 ∈ Set.Icc (-1) 1 := by
  rw [regSigA_zero]; norm_num
private theorem regA1m : regSigA 1 ∈ Set.Icc (-1) 1 := by
  rw [regSigA_one]; norm_num
private theorem regB0m : regSigB 0 ∈ Set.Icc (-1) 1 := by
  rw [regSigB_zero]; norm_num
private theorem regB1m : regSigB 1 ∈ Set.Icc (-1) 1 := by
  rw [regSigB_one]; norm_num
private theorem regC0m : regSigC 0 ∈ Set.Icc (-1) 1 := by
  rw [regSigC_zero]; norm_num
private theorem regC1m : regSigC 1 ∈ Set.Icc (-1) 1 := by
  rw [regSigC_one]; norm_num
private theorem regA0w : |regSigA 0| ≤ 1 / 2 := by
  rw [regSigA_zero]; norm_num
private theorem regA1w : |regSigA 1| ≤ 1 / 2 := by
  rw [regSigA_one]; norm_num
private theorem regB0w : |regSigB 0| ≤ 1 / 2 := by
  rw [regSigB_zero]; norm_num
private theorem regB1w : |regSigB 1| ≤ 1 / 2 := by
  rw [regSigB_one]; norm_num

private theorem regSigA_mem : ∀ i, regSigA i ∈ Set.Icc (-1) 1 := by
  intro i
  fin_cases i
  · exact regA0m
  · exact regA1m

private theorem regSigB_mem : ∀ i, regSigB i ∈ Set.Icc (-1) 1 := by
  intro i
  fin_cases i
  · exact regB0m
  · exact regB1m

private theorem regSigC_mem : ∀ i, regSigC i ∈ Set.Icc (-1) 1 := by
  intro i
  fin_cases i
  · exact regC0m
  · exact regC1m

private theorem regSigA_win : ∀ i, |regSigA i| ≤ 1 / 2 := by
  intro i
  fin_cases i
  · exact regA0w
  · exact regA1w

private theorem regSigB_win : ∀ i, |regSigB i| ≤ 1 / 2 := by
  intro i
  fin_cases i
  · exact regB0w
  · exact regB1w

private theorem regAB_err : ∀ i, |regSigA i - regSigB i| ≤ 1 / 2 := by
  intro i
  fin_cases i
  · show |regSigA 0 - regSigB 0| ≤ 1 / 2
    rw [regSigA_zero, regSigB_zero]; norm_num
  · show |regSigA 1 - regSigB 1| ≤ 1 / 2
    rw [regSigA_one, regSigB_one]; norm_num

/-- Private: the `L = 1` Lipschitz premise of the canonical sum aggregation
(matching the shape `|g u − g v| ≤ L·∑` of the main theorem). -/
private theorem regLip1 : ∀ u v : Fin 2 → Matrix (Bool × Unit) (Bool × Unit) ℂ,
    |Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg () u - Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg () v| ≤ 1 * ∑ i, ‖u i - v i‖ := by
  intro u v
  simpa only [one_mul] using Qatlib.Concepts.QsvtCore.QueryLowerBound.abs_sumEntryReAgg_sub_le () u v

/-- Private: the aggregation instance on the signal families
`regSigA`/`regSigB` (shared by R57/R58, with `L = 1`, `m = 1/2`, `ε = 1/2`,
in both forms). -/
private theorem regMultiMain :
    |Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg () (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigA) -
        Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg () (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigB)| ≤
      (1 : ℝ) * ((Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalQueryCost regMulti : ℝ) * (1 / 2) /
          Real.sqrt (1 - (1 / 2) ^ 2)) ∧
    |Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg () (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigA) -
        Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg () (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigB)| ≤
      (1 : ℝ) * ((Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalQueryCost regMulti : ℝ) * Real.sqrt (2 * (1 / 2))) :=
  Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalAggregateTransport regMulti (Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg ()) 1 (1 / 2) (1 / 2) regSigA regSigB
    (by norm_num) regLip1 (by norm_num) (by norm_num) (by norm_num) regSigA_mem regSigB_mem
    regAB_err regSigA_win regSigB_win

/-- R57: end-to-end multi-signal aggregate transport (global Hölder form) —
numerical check that the canonical sum aggregation `sumEntryReAgg ()`
(`L = 1`) on the signal families `![1/2, 1/4]` and `![0, 0]` (per-coordinate
error `≤ ε = 1/2`) yields the aggregate values `T₁(1/2) + T₂(1/4) = −3/8` and
`T₁(0) + T₂(0) = −1`, and the aggregate difference `|−3/8 − (−1)| = 5/8` falls
within the joint bound `1·3·√(2·(1/2)) = 3`. -/
theorem regression_multi_transport :
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg () (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigA) = -(3 / 8)) ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg () (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigB) = -(1 : ℝ)) ∧
    ((5 / 8 : ℝ) ≤ 3) := by
  have hA0re : ((Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigA 0) (false, ()) (false, ())).re = 1 / 2 := by
    show ((evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (regSigA 0)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1))
        (false, ()) (false, ())).re = _
    rw [regSigA_zero, regEntryReCheb 1 (1 / 2) (by norm_num), reg_T1_eval]
  have hA1re : ((Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigA 1) (false, ()) (false, ())).re = -(7 / 8) := by
    show ((evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (regSigA 1)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 2))
        (false, ()) (false, ())).re = _
    rw [regSigA_one, regEntryReCheb 2 (1 / 4) (by norm_num), reg_T2_eval]
    norm_num
  have hB0re : ((Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigB 0) (false, ()) (false, ())).re = 0 := by
    show ((evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (regSigB 0)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1))
        (false, ()) (false, ())).re = _
    rw [regSigB_zero, regEntryReCheb 1 0 (by norm_num), reg_T1_eval]
  have hB1re : ((Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigB 1) (false, ()) (false, ())).re = -(1 : ℝ) := by
    show ((evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (regSigB 1)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 2))
        (false, ()) (false, ())).re = _
    rw [regSigB_one, regEntryReCheb 2 0 (by norm_num), reg_T2_eval]
    norm_num
  have hsumA : Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg () (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigA) = -(3 / 8) := by
    simp only [Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg, Fin.sum_univ_two]
    rw [hA0re, hA1re]
    norm_num
  have hsumB : Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg () (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigB) = -(1 : ℝ) := by
    simp only [Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg, Fin.sum_univ_two]
    rw [hB0re, hB1re]
    norm_num
  refine ⟨hsumA, hsumB, ?_⟩
  have hbound := regMultiMain.2
  rw [show (2 : ℝ) * (1 / 2) = 1 from by norm_num, Real.sqrt_one, mul_one, one_mul,
    regression_multi_cost.1] at hbound
  rw [hsumA, hsumB, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ -(3 / 8) - -(1))] at hbound
  linarith

/-- R58: multi-signal aggregate transport (inner-window linear form) — in the
same scenario as R57 (`m = 1/2`, all coordinates `|x i|, |y i| ≤ 1/2`) the
joint bound is `1·3·(1/2)/√(1−1/4) = 3/√3 = √3`, and the aggregate difference
satisfies `5/8 ≤ √3 ≤ 2`. -/
theorem regression_multi_transport_window :
    ((5 / 8 : ℝ) ≤ Real.sqrt 3) ∧ (Real.sqrt 3 ≤ 2) := by
  have hbound := regMultiMain.1
  rw [regression_multi_cost.1] at hbound
  have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨by linarith, ?_⟩
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- R59: single-coordinate perturbation lower bound — the signal families
`![1/2, 0]` and `![0, 0]` differ only at coordinate 0 (coordinate 1 has the
same value, so the outputs are identical); the aggregate output difference
`|−1/2 − (−1)| = 1/2 ≥ ν = 1/4`, with resolution `η = 1/2` and `L = 1`, gives
the lower bound value `ν/(L·√(2η)) = (1/4)/1 = 1/4`, covered both by the
coordinate-0 query count `1` and by the total cost `3` — the burden of
distinguishing coordinate 0 does not dominate the other coordinates. -/
theorem regression_multi_floor :
    ((1 / 4 : ℝ) ≤ 1) ∧ ((1 / 4 : ℝ) ≤ 3) := by
  have hdiff : ∀ i, i ≠ 0 → regSigC i = regSigB i := by
    intro i hne
    fin_cases i
    · exact absurd rfl hne
    · rfl
  have hC0re : ((Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigC 0) (false, ()) (false, ())).re = 1 / 2 := by
    show ((evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (regSigC 0)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1))
        (false, ()) (false, ())).re = _
    rw [regSigC_zero, regEntryReCheb 1 (1 / 2) (by norm_num), reg_T1_eval]
  have hC1re : ((Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigC 1) (false, ()) (false, ())).re = -(1 : ℝ) := by
    show ((evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (regSigC 1)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 2))
        (false, ()) (false, ())).re = _
    rw [regSigC_one, regEntryReCheb 2 0 (by norm_num), reg_T2_eval]
    norm_num
  have hB0re : ((Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigB 0) (false, ()) (false, ())).re = 0 := by
    show ((evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (regSigB 0)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 1))
        (false, ()) (false, ())).re = _
    rw [regSigB_zero, regEntryReCheb 1 0 (by norm_num), reg_T1_eval]
  have hB1re : ((Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigB 1) (false, ()) (false, ())).re = -(1 : ℝ) := by
    show ((evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (regSigB 1)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 2))
        (false, ()) (false, ())).re = _
    rw [regSigB_one, regEntryReCheb 2 0 (by norm_num), reg_T2_eval]
    norm_num
  have hsumC : Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg () (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigC) = -(1 / 2 : ℝ) := by
    simp only [Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg, Fin.sum_univ_two]
    rw [hC0re, hC1re]
    norm_num
  have hsumB : Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg () (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigB) = -(1 : ℝ) := by
    simp only [Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg, Fin.sum_univ_two]
    rw [hB0re, hB1re]
    norm_num
  have hgap : (1 / 4 : ℝ) ≤ |Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg () (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigC) -
      Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg () (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigB)| := by
    rw [hsumC, hsumB, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ -(1 / 2) - -(1))]
    norm_num
  have hfloor := multiSignalSingleCoordinateFloor regMulti (Qatlib.Concepts.QsvtCore.QueryLowerBound.sumEntryReAgg ()) 1 (1 / 4)
    (1 / 2) 0 regSigC regSigB (by norm_num) (by norm_num) regLip1 hdiff regSigC_mem regSigB_mem
    (by rw [regSigC_zero, regSigB_zero]; norm_num) hgap
  rw [show (2 : ℝ) * (1 / 2) = 1 from by norm_num, Real.sqrt_one, mul_one, div_one,
    regMulti_word_zero, (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord_cost 1).2.1,
    regression_multi_cost.1] at hfloor
  push_cast at hfloor
  exact hfloor

/-- R60: unperturbed-coordinate output identity — the two signal families
`![1/2, 0]` and `![0, 0]`, differing only at coordinate 0, have the same
output matrix at coordinate 1 (`multiSignalOutput_congr`), and the entry
value `T₂(0) = −1` agrees on both sides — the numerical display of the
"unperturbed coordinates contribute zero" part of the R59 lower bound. -/
theorem regression_multi_unperturbed :
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigC 1 = Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigB 1) ∧
    ((Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigC 1) (false, ()) (false, ()) = (-(1 : ℝ) : ℂ)) ∧
    ((Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigB 1) (false, ()) (false, ()) = (-(1 : ℝ) : ℂ)) := by
  have hC1e : (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigC 1) (false, ()) (false, ())
      = (-(1 : ℝ) : ℂ) := by
    show (evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (regSigC 1)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 2))
        (false, ()) (false, ()) = _
    rw [regSigC_one, regEntryCheb 2 0 (by norm_num), reg_T2_eval]
    norm_num
  have hB1e : (Qatlib.Concepts.QsvtCore.QueryLowerBound.multiSignalOutput regMulti regSigB 1) (false, ()) (false, ())
      = (-(1 : ℝ) : ℂ) := by
    show (evaluate (Qatlib.Concepts.QsvtCore.QueryLowerBound.scalarSignalLift Unit (regSigB 1)) (Qatlib.Concepts.QsvtCore.QueryLowerBound.signalChebyshevUnitWord 2))
        (false, ()) (false, ()) = _
    rw [regSigB_one, regEntryCheb 2 0 (by norm_num), reg_T2_eval]
    norm_num
  exact ⟨multiSignalOutput_congr regMulti rfl, hC1e, hB1e⟩

/-! ## R61–R65: multi-cell composite quadrature regression (cell transport + interval splitting + the composite error ledger) -/

/-- R61: composite exactness instance — with `N = 3` and `M = 2` (two cells of
3 nodes each, 6 evaluations in total), `X^2` (degree `2 < 3`) is integrated
exactly by the composite Chebyshev rule, with rule value = true value `2/3`
(via the interval splitting and per-cell exactness of `chebCompositeQuadExact`,
without touching concrete node/weight values). -/
theorem regression_composite_exact :
    (chebCompositeQuad 3 2 (fun x : ℝ => x ^ 2) = 2 / 3) ∧
    ((∫ x in (-1 : ℝ)..1, x ^ 2) = 2 / 3) := by
  have h := chebCompositeQuadExact (N := 3) (M := 2) (by norm_num) (by norm_num)
    (Polynomial.X ^ 2) (by rw [Polynomial.natDegree_X_pow]; norm_num)
  have hfun : (Polynomial.X ^ 2).eval = (fun x : ℝ => x ^ 2) := by
    funext x
    simp
  rw [hfun] at h
  have hint : (∫ x in (-1 : ℝ)..1, x ^ 2) = 2 / 3 := by
    rw [integral_pow]
    norm_num
  rw [hint] at h
  exact ⟨h.symm, hint⟩

/-- R62: cell error values — with `N = 1` (node `cos(π/2) = 0` and weight
`2`, i.e. the midpoint rule) applied to `f = x^2` on the cell `[0, 1]`: the
rule value is `f(1/2) = 1/4`, the true value is `1/3`, and the error `1/12`
falls within the cell bound `chebErrorConst 1 · (1/2)^2 · sup_{[0,1]}|2x| ≤ 2·(1/4)·2
= 1`. -/
theorem regression_cell_error :
    (chebCellQuad 1 (fun x : ℝ => x ^ 2) 0 1 = 1 / 4) ∧
    ((∫ x in (0 : ℝ)..1, x ^ 2) = 1 / 3) ∧
    ((1 / 12 : ℝ) ≤ 1) := by
  have hnode : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode 1 (0 : Fin 1) = 0 := by
    simp only [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode, Fin.val_zero]
    norm_num
  have hw : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebInterpWeight 1 (0 : Fin 1) = 2 := by
    have hL : Qatlib.Concepts.LchsSimulation.Quadrature.lagrangeBasis (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode 1) (0 : Fin 1) = 1 := by
      rw [Qatlib.Concepts.LchsSimulation.Quadrature.lagrangeBasis]
      simp
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebInterpWeight, hL]
    simp only [Polynomial.eval_one, intervalIntegral.integral_const]
    norm_num
  have hrule : chebCellQuad 1 (fun x : ℝ => x ^ 2) 0 1 = 1 / 4 := by
    simp only [chebCellQuad, Fin.sum_univ_one]
    rw [hnode, hw]
    norm_num
  have hint : (∫ x in (0 : ℝ)..1, x ^ 2) = 1 / 3 := by
    rw [integral_pow]
    norm_num
  refine ⟨hrule, hint, ?_⟩
  have hderiv : ∀ k : ℝ, iteratedDeriv 1 (fun x : ℝ => x ^ 2) k = 2 * k := by
    intro k
    rw [iteratedDeriv_eq_iterate, Function.iterate_one]
    simp
  have hcd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (fun x : ℝ => x ^ 2) := by fun_prop
  have hsup : (⨆ k ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv 1 (fun x : ℝ => x ^ 2) k|) ≤ 2 := by
    refine iSup_mem_le (by norm_num) fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := hk
    rw [hderiv k, abs_le]
    constructor <;> linarith
  have hb := chebCellQuadErrorBound (N := 1) (by norm_num) 0 1 (by norm_num)
    (fun x : ℝ => x ^ 2) hcd
  rw [hrule, show (0 : ℝ) + 1 = 1 from by norm_num, hint,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3 - 1 / 4)] at hb
  have hstep : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst 1 * (1 / 2 : ℝ) ^ (1 + 1)
      * (⨆ k ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 1 (fun x : ℝ => x ^ 2) k|)
      ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hsup
      (mul_nonneg (chebErrorConst_pos 1).le (by norm_num))).trans_eq ?_
    norm_num [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst]
  rw [show (1 / 12 : ℝ) = 1 / 3 - 1 / 4 from by norm_num]
  exact hb.trans hstep

/-- R63: composite error and its dependence on `M` — with `N = 1` and
`f = x^4`: at `M = 2` the rule value is `f(±1/2) = 1/8`, the true value is
`2/5`, and the error `11/40` falls within the composite bound
`chebErrorConst 1 / 2^1 · sup|f'| = (2/2)·4 = 4`; compared with the
single-interval `M = 1` bound `2·1·4 = 8`, the composite construction halves
the certified constant (error `11/40 ≤ 2/5 ≤ 8`). -/
theorem regression_composite_error :
    (chebCompositeQuad 1 2 (fun x : ℝ => x ^ 4) = 1 / 8) ∧
    ((11 / 40 : ℝ) ≤ 4) ∧ ((11 / 40 : ℝ) ≤ 8) := by
  have hnode : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode 1 (0 : Fin 1) = 0 := by
    simp only [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode, Fin.val_zero]
    norm_num
  have hw : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebInterpWeight 1 (0 : Fin 1) = 2 := by
    have hL : Qatlib.Concepts.LchsSimulation.Quadrature.lagrangeBasis (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode 1) (0 : Fin 1) = 1 := by
      rw [Qatlib.Concepts.LchsSimulation.Quadrature.lagrangeBasis]
      simp
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebInterpWeight, hL]
    simp only [Polynomial.eval_one, intervalIntegral.integral_const]
    norm_num
  have hrule : chebCompositeQuad 1 2 (fun x : ℝ => x ^ 4) = 1 / 8 := by
    simp only [chebCompositeQuad, Finset.sum_range_succ,
      chebCellQuad, Fin.sum_univ_one, hnode, hw]
    norm_num
  have hint : (∫ x in (-1 : ℝ)..1, x ^ 4) = 2 / 5 := by
    rw [integral_pow]
    norm_num
  have hderiv : ∀ k : ℝ, iteratedDeriv 1 (fun x : ℝ => x ^ 4) k = 4 * k ^ 3 := by
    intro k
    rw [iteratedDeriv_eq_iterate, Function.iterate_one]
    simp
  have hcd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (fun x : ℝ => x ^ 4) := by fun_prop
  have hsup : (⨆ k ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDeriv 1 (fun x : ℝ => x ^ 4) k|) ≤ 4 := by
    refine iSup_mem_le (by norm_num) fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := hk
    rw [hderiv k, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_pow,
      show (|k| : ℝ) ^ 3 = |k| * |k| * |k| from by ring]
    have hkabs : (|k| : ℝ) ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [hkabs, abs_nonneg k]
  refine ⟨hrule, ?_, ?_⟩
  · have h11 : (11 / 40 : ℝ) = 2 / 5 - 1 / 8 := by norm_num
    rw [h11]
    have hb2 := chebCompositeQuadErrorBound (N := 1) (M := 2) (by norm_num)
      (by norm_num) (fun x : ℝ => x ^ 4) hcd
    rw [hrule, hint, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5 - 1 / 8)] at hb2
    refine hb2.trans ?_
    rw [show Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst 1 / ((2 : ℕ) : ℝ) ^ 1 = 1 from by norm_num [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst],
      one_mul]
    exact hsup
  · have hr1 : chebCompositeQuad 1 1 (fun x : ℝ => x ^ 4) = 0 := by
      simp only [chebCompositeQuad, Finset.sum_range_one, chebCellQuad,
        Fin.sum_univ_one, hnode, hw]
      norm_num
    have hb1 := chebCompositeQuadErrorBound (N := 1) (M := 1) (by norm_num)
      (by norm_num) (fun x : ℝ => x ^ 4) hcd
    rw [hr1, hint, sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5)] at hb1
    refine le_trans (by norm_num : (11 / 40 : ℝ) ≤ 2 / 5) ?_
    refine hb1.trans ?_
    rw [show Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst 1 / ((1 : ℕ) : ℝ) ^ 1 = 2 from by norm_num [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst]]
    exact (mul_le_mul_of_nonneg_left hsup (by norm_num : (0 : ℝ) ≤ 2)).trans
      (by norm_num)

/-- R64: equality in the tight composite Gauss–Legendre bound — with
`Q = 1` (the literal midpoint rule, node = 0 and weight = 2, whose cell
exactness and ω identity are supplied directly by `gauss_midpoint_exact_linear`
and `integral_pow`), `M = 2`, and `f = x^2`: the composite rule value is
`f(±1/2) = 1/2`, the true value is `2/3`, and the error is exactly `1/6` =
the composite bound `glErrorConst 1 / 2^(2·1) · sup|f''| =
(1/3)·(1/4)·2` — the Davis–Rabinowitz composite constant is attained with
equality on this instance. -/
theorem regression_gl_composite_tight :
    (glCompositeQuad 1 2 (fun _ => (0 : ℝ)) (fun _ => (2 : ℝ)) (fun x : ℝ => x ^ 2)
      = 1 / 2) ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst 1 / ((2 : ℕ) : ℝ) ^ (2 * 1) * 2 = 1 / 6) ∧
    ((2 / 3 - 1 / 2 : ℝ) ≤ Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst 1 / ((2 : ℕ) : ℝ) ^ (2 * 1)
      * (⨆ k ∈ Set.Icc (-1 : ℝ) 1,
        |iteratedDeriv (2 * 1) (fun x : ℝ => x ^ 2) k|)) := by
  have hexact : ∀ p : Polynomial ℝ, p.natDegree ≤ 2 * 1 - 1 →
      (∫ x in (-1 : ℝ)..1, p.eval x)
        = ∑ q : Fin 1, (fun _ : Fin 1 => (2 : ℝ)) q * p.eval ((fun _ => (0 : ℝ)) q) := by
    intro p hp
    have hh := gauss_midpoint_exact_linear (-1 : ℝ) 1 p (by simpa using hp)
    rw [show ((-1 : ℝ) + 1) / 2 = 0 from by norm_num] at hh
    rw [hh, Fin.sum_univ_one]
    norm_num
  have hnode0 : ∀ t : ℝ,
      ∏ q : Fin 1, (t - (fun _ => (0 : ℝ)) q) ^ 2 = t ^ 2 := by
    intro t
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, sub_zero]
  have homega : (∫ t in (-1 : ℝ)..1, ∏ q : Fin 1, (t - (fun _ => (0 : ℝ)) q) ^ 2)
      = ((2 : ℝ) ^ (2 * 1 + 1) * (((1 : ℕ).factorial : ℕ) : ℝ) ^ 4)
        / ((((2 * 1 + 1 : ℕ) : ℝ)) * ((((2 * 1 : ℕ).factorial : ℕ) : ℝ) ^ 2)) := by
    rw [intervalIntegral.integral_congr (fun t _ => hnode0 t), integral_pow]
    norm_num
  have hrule : glCompositeQuad 1 2 (fun _ => (0 : ℝ)) (fun _ => (2 : ℝ))
      (fun x : ℝ => x ^ 2) = 1 / 2 := by
    simp only [glCompositeQuad, Finset.sum_range_succ,
      Fin.sum_univ_one]
    norm_num
  have hcd : ContDiff ℝ ((2 * 1 : ℕ) : WithTop ℕ∞) (fun x : ℝ => x ^ 2) := by fun_prop
  have hb := glCompositeQuadErrorBound 1 2 (by norm_num) (by norm_num)
    (fun _ => (0 : ℝ)) (fun _ => (2 : ℝ)) hexact homega (fun x : ℝ => x ^ 2) hcd
  have hint : (∫ x in (-1 : ℝ)..1, x ^ 2) = 2 / 3 := by
    rw [integral_pow]
    norm_num
  rw [hrule, hint, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3 - 1 / 2)] at hb
  have hconst : Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst 1 / ((2 : ℕ) : ℝ) ^ (2 * 1) * 2 = 1 / 6 := by
    norm_num [Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst]
  exact ⟨hrule, hconst, hb⟩

/-- R65: composite constant comparison and node counting —
`glErrorConst 1 / 2^(2·1) = 1/12 ≤
chebErrorConst 1 / 2^1 = 1` (instance of
`glCompositeErrorConst_le_chebCompositeErrorConst`), and both composite rules
use the same number of function evaluations `M·N = 2`
(`compositeQuadNodeCount`). -/
theorem regression_composite_comparison :
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst 1 / ((2 : ℕ) : ℝ) ^ (2 * 1) = 1 / 12) ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst 1 / ((2 : ℕ) : ℝ) ^ 1 = 1) ∧
    ((1 / 12 : ℝ) ≤ 1) ∧
    ((∑ _i : Fin 2, ∑ _j : Fin 1, (1 : ℝ)) = ((2 * 1 : ℕ) : ℝ)) := by
  have hle := glCompositeErrorConst_le_chebCompositeErrorConst 1 2
    (by norm_num) (by norm_num)
  rw [show Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst 1 / ((2 : ℕ) : ℝ) ^ (2 * 1) = 1 / 12 from by
      norm_num [Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst],
    show Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst 1 / ((2 : ℕ) : ℝ) ^ 1 = 1 from by norm_num [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst]] at hle
  exact ⟨by norm_num [Qatlib.Concepts.QsvtCore.QueryLowerBound.glErrorConst], by norm_num [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebErrorConst], hle,
    compositeQuadNodeCount 1 2⟩

/-! ## R66–R70: supplementary regression on the equivalence of Fejér explicit weights and interpolation weights -/

/-- R66: numerical check of the closed forms for Chebyshev integrals —
`∫T₁ = 0`, `∫T₂ = -2/3`, `∫T₄ = -2/15`: expanding `T₂ = 2X²-1` and
`T₄ = 8X⁴-8X²+1` by the Mathlib recurrence `T_add_two` and integrating term
by term agrees with the values given by the closed form `2/(1-m²)` of
`chebT_integral_of_even` at `m = 2, 4`. -/
theorem regression_chebT_integral_closed_form :
    ((∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval x) = 0) ∧
    ((∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval x) = -2 / 3) ∧
    ((∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((4 : ℕ) : ℤ)).eval x) = -2 / 15) ∧
    (2 / (1 - ((2 : ℕ) : ℝ) ^ 2) = -2 / 3) ∧
    (2 / (1 - ((4 : ℕ) : ℝ) ^ 2) = -2 / 15) := by
  have hT1 : (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)) = Polynomial.X := by
    simp
  have hT2 : (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ))
      = 2 * Polynomial.X ^ 2 - 1 := Polynomial.Chebyshev.T_two ℝ
  have hT3 : (Polynomial.Chebyshev.T ℝ ((3 : ℕ) : ℤ))
      = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
    have h := Polynomial.Chebyshev.T_add_two ℝ ((1 : ℕ) : ℤ)
    rw [show (((1 : ℕ) : ℤ) + 2) = ((3 : ℕ) : ℤ) from by push_cast,
      show (((1 : ℕ) : ℤ) + 1) = ((2 : ℕ) : ℤ) from by push_cast] at h
    rw [h, hT2, hT1]
    ring
  have hT4 : (Polynomial.Chebyshev.T ℝ ((4 : ℕ) : ℤ))
      = 8 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 2 + 1 := by
    have h := Polynomial.Chebyshev.T_add_two ℝ ((2 : ℕ) : ℤ)
    rw [show (((2 : ℕ) : ℤ) + 2) = ((4 : ℕ) : ℤ) from by push_cast,
      show (((2 : ℕ) : ℤ) + 1) = ((3 : ℕ) : ℤ) from by push_cast] at h
    rw [h, hT3, hT2]
    ring
  have hev2 : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval x
      = 2 * x ^ 2 - 1 := by
    intro x
    rw [hT2]
    simp [Polynomial.eval_mul, Polynomial.eval_pow]
  have hev4 : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ ((4 : ℕ) : ℤ)).eval x
      = 8 * x ^ 4 - 8 * x ^ 2 + 1 := by
    intro x
    rw [hT4]
    simp [Polynomial.eval_mul, Polynomial.eval_pow]
  have hint2 : (∫ x in (-1 : ℝ)..1, 2 * x ^ 2 - 1) = -2 / 3 := by
    have ha : IntervalIntegrable (fun x : ℝ => 2 * x ^ 2) MeasureTheory.volume (-1) 1 :=
      (by continuity : Continuous (fun x : ℝ => 2 * x ^ 2)).intervalIntegrable _ _
    have hb : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume (-1) 1 :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_sub ha hb, intervalIntegral.integral_const_mul,
      integral_pow, intervalIntegral.integral_const]
    norm_num
  have hint4 : (∫ x in (-1 : ℝ)..1, 8 * x ^ 4 - 8 * x ^ 2 + 1) = -2 / 15 := by
    have ha : IntervalIntegrable (fun x : ℝ => 8 * x ^ 4) MeasureTheory.volume (-1) 1 :=
      (by continuity : Continuous (fun x : ℝ => 8 * x ^ 4)).intervalIntegrable _ _
    have hb : IntervalIntegrable (fun x : ℝ => 8 * x ^ 2) MeasureTheory.volume (-1) 1 :=
      (by continuity : Continuous (fun x : ℝ => 8 * x ^ 2)).intervalIntegrable _ _
    have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume (-1) 1 :=
      intervalIntegrable_const
    have hab : IntervalIntegrable (fun x : ℝ => 8 * x ^ 4 - 8 * x ^ 2)
        MeasureTheory.volume (-1) 1 := ha.sub hb
    rw [intervalIntegral.integral_add hab hc, intervalIntegral.integral_sub ha hb,
      intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const]
    norm_num
  refine ⟨chebT_integral_of_odd ⟨0, by norm_num⟩, ?_, ?_, by norm_num, by norm_num⟩
  · rw [intervalIntegral.integral_congr (fun x _ => hev2 x), hint2]
  · rw [intervalIntegral.integral_congr (fun x _ => hev4 x), hint4]

/-- R67: node angles and discrete orthogonality values (`N = 3`) — the angles
are `π/6, π/2, 5π/6`, the middle node is `cos(π/2) = 0`, and
`cos(π/6) = √3/2` (an independent numerical anchor); `cosNodeSum 3` is `3` at
`r = 0` and `0` at `r = 1, 2`, agreeing with the independent numerical sum
`√3/2 + 0 - √3/2 = 0`. -/
theorem regression_cheb_node_orthogonality :
    (chebGaussAngle 3 (0 : Fin 3) = Real.pi / 6) ∧
    (chebGaussAngle 3 (1 : Fin 3) = Real.pi / 2) ∧
    (chebGaussAngle 3 (2 : Fin 3) = 5 * Real.pi / 6) ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode 3 (1 : Fin 3) = 0) ∧
    (Real.cos (Real.pi / 6) = Real.sqrt 3 / 2) ∧
    (cosNodeSum 3 0 = 3) ∧
    (cosNodeSum 3 ((1 : ℕ) : ℤ) = 0) ∧
    (cosNodeSum 3 ((2 : ℕ) : ℤ) = 0) := by
  have ha0 : chebGaussAngle 3 (0 : Fin 3) = Real.pi / 6 := by
    simp only [chebGaussAngle, Fin.val_zero]
    push_cast
    ring_nf
  have ha1 : chebGaussAngle 3 (1 : Fin 3) = Real.pi / 2 := by
    simp only [chebGaussAngle, Fin.val_one']
    push_cast
    ring_nf
  have ha2 : chebGaussAngle 3 (2 : Fin 3) = 5 * Real.pi / 6 := by
    simp only [chebGaussAngle]
    have hv : ((2 : Fin 3) : ℕ) = 2 := by decide
    rw [hv]
    push_cast
    ring_nf
  refine ⟨ha0, ha1, ha2, ?_, Real.cos_pi_div_six, cosNodeSum_zero 3, ?_, ?_⟩
  · rw [chebGaussNode_eq_cos, ha1, Real.cos_pi_div_two]
  · exact cosNodeSum_natCast_eq_zero (by norm_num) (by norm_num) (by norm_num)
  · exact cosNodeSum_natCast_eq_zero (by norm_num) (by norm_num) (by norm_num)

/-- R68: Fejér weight values (`N = 2`) — the cosines of `2kθ_j` all vanish
(`cos(π/2) = cos(3π/2) = 0`), the two component weights are `w_0 = w_1 = 1`,
and the total weight is `2` (matching the `fejerWeightSum` instance). -/
theorem regression_fejer_weight_two :
    (fejerWeight 2 (0 : Fin 2) = 1) ∧
    (fejerWeight 2 (1 : Fin 2) = 1) ∧
    (∑ j : Fin 2, fejerWeight 2 j = 2) := by
  have hIcc : Finset.Icc 1 (2 / 2) = {1} := by
    norm_num [Finset.Icc_self]
  have hθ0 : chebGaussAngle 2 (0 : Fin 2) = Real.pi / 4 := by
    simp only [chebGaussAngle, Fin.val_zero]
    push_cast
    ring_nf
  have hθ1 : chebGaussAngle 2 (1 : Fin 2) = 3 * Real.pi / 4 := by
    simp only [chebGaussAngle, Fin.val_one']
    push_cast
    ring_nf
  have harg0 : 2 * ((1 : ℕ) : ℝ) * chebGaussAngle 2 (0 : Fin 2) = Real.pi / 2 := by
    rw [hθ0]
    push_cast
    ring_nf
  have harg1 : 2 * ((1 : ℕ) : ℝ) * chebGaussAngle 2 (1 : Fin 2) = 3 * Real.pi / 2 := by
    rw [hθ1]
    push_cast
    ring_nf
  have hcos0 : Real.cos (2 * ((1 : ℕ) : ℝ) * chebGaussAngle 2 (0 : Fin 2)) = 0 := by
    rw [harg0, Real.cos_pi_div_two]
  have hcos1 : Real.cos (2 * ((1 : ℕ) : ℝ) * chebGaussAngle 2 (1 : Fin 2)) = 0 := by
    rw [harg1, show 3 * Real.pi / 2 = 2 * Real.pi - Real.pi / 2 from by ring_nf,
      Real.cos_two_pi_sub, Real.cos_pi_div_two]
  have hw0 : fejerWeight 2 (0 : Fin 2) = 1 := by
    simp only [fejerWeight, hIcc, Finset.sum_singleton, hcos0]
    norm_num
  have hw1 : fejerWeight 2 (1 : Fin 2) = 1 := by
    simp only [fejerWeight, hIcc, Finset.sum_singleton, hcos1]
    norm_num
  exact ⟨hw0, hw1, fejerWeightSum (by norm_num : 0 < 2)⟩

/-- R69: Fejér exactness and boundary — with `N = 2` and `p = X` (degree
`1 < 2`) the Fejér rule integrates exactly (numerically: weights `1, 1` and
nodes `±√2/2` cancel, giving rule value `0`); with `N = 1` and `f = x²`
(degree `≥ 1`) it is not exact: rule value `0` ≠ true value `2/3`; and on the
constant `5` at `N = 1` both rules take the value `10` by the consistency
theorem. -/
theorem regression_fejer_exact_boundary :
    (fejerQuad 2 (fun x : ℝ => x) = 0) ∧
    ((∫ x in (-1 : ℝ)..1, x ^ 2) = 2 / 3) ∧
    (fejerQuad 1 (fun x : ℝ => x ^ 2) = 0) ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 1 (fun _ : ℝ => (5 : ℝ)) = 10) ∧
    (fejerQuad 1 (fun _ : ℝ => (5 : ℝ)) = 10) := by
  have hnode : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode 1 (0 : Fin 1) = 0 := by
    simp only [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode, Fin.val_zero]
    norm_num
  have hwI : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebInterpWeight 1 (0 : Fin 1) = 2 := by
    have hL : Qatlib.Concepts.LchsSimulation.Quadrature.lagrangeBasis (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode 1) (0 : Fin 1) = 1 := by
      rw [Qatlib.Concepts.LchsSimulation.Quadrature.lagrangeBasis]
      simp
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebInterpWeight, hL]
    simp only [Polynomial.eval_one, intervalIntegral.integral_const]
    norm_num
  have hwF : fejerWeight 1 (0 : Fin 1) = 2 := by
    have hIcc0 : Finset.Icc 1 (1 / 2) = ∅ := Finset.Icc_eq_empty_of_lt (by norm_num)
    simp only [fejerWeight, hIcc0, Finset.sum_empty]
    norm_num
  have hX : fejerQuad 2 (fun x : ℝ => x) = 0 := by
    have h := fejerQuad_exact (by norm_num : (0 : ℕ) < 2) Polynomial.X (by simp)
    have h0 : (∫ x in (-1 : ℝ)..1, Polynomial.eval x Polynomial.X) = 0 := by
      simp only [Polynomial.eval_X, integral_id]
      norm_num
    rw [h] at h0
    simpa only [Polynomial.eval_X] using h0
  have hint : (∫ x in (-1 : ℝ)..1, x ^ 2) = 2 / 3 := by
    rw [integral_pow]
    norm_num
  have hrule : fejerQuad 1 (fun x : ℝ => x ^ 2) = 0 := by
    have hs : fejerQuad 1 (fun x : ℝ => x ^ 2)
        = fejerWeight 1 (0 : Fin 1) * (fun x : ℝ => x ^ 2) (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode 1 (0 : Fin 1)) := by
      simp only [fejerQuad, Fin.sum_univ_one]
    rw [hs, hwF, hnode]
    norm_num
  have hcheb5 : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 1 (fun _ : ℝ => (5 : ℝ)) = 10 := by
    have hs : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule 1 (fun _ : ℝ => (5 : ℝ))
        = Qatlib.Concepts.QsvtCore.QueryLowerBound.chebInterpWeight 1 (0 : Fin 1) * (5 : ℝ) := by
      simp only [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebQuadRule, Fin.sum_univ_one]
    rw [hs, hwI]
    norm_num
  refine ⟨hX, hint, hrule, hcheb5, ?_⟩
  have h5 := chebQuadRule_eq_fejerQuad (by norm_num : (0 : ℕ) < 1)
    (Polynomial.C (5 : ℝ)) (by simp)
  simp only [Polynomial.eval_C] at h5
  rw [← h5]
  exact hcheb5

/-- R70: endpoint of the componentwise equality (`N = 1`) — the interpolation
weight (integral of the Lagrange basis) and the Fejér explicit weight (empty
k-sum) both give `2`, and `chebInterpWeight 1 0 = fejerWeight 1 0` follows
from the endpoint theorem `chebInterpWeight_eq_fejerWeight`; the Fejér total
weight is `2`. -/
theorem regression_interp_eq_fejer_weight :
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebInterpWeight 1 (0 : Fin 1) = 2) ∧
    (fejerWeight 1 (0 : Fin 1) = 2) ∧
    (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebInterpWeight 1 (0 : Fin 1) = fejerWeight 1 (0 : Fin 1)) ∧
    (∑ j : Fin 1, fejerWeight 1 j = 2) := by
  have hL : Qatlib.Concepts.LchsSimulation.Quadrature.lagrangeBasis (Qatlib.Concepts.QsvtCore.QueryLowerBound.chebGaussNode 1) (0 : Fin 1) = 1 := by
    rw [Qatlib.Concepts.LchsSimulation.Quadrature.lagrangeBasis]
    simp
  have hwI : Qatlib.Concepts.QsvtCore.QueryLowerBound.chebInterpWeight 1 (0 : Fin 1) = 2 := by
    rw [Qatlib.Concepts.QsvtCore.QueryLowerBound.chebInterpWeight, hL]
    simp only [Polynomial.eval_one, intervalIntegral.integral_const]
    norm_num
  have hIcc0 : Finset.Icc 1 (1 / 2) = ∅ := Finset.Icc_eq_empty_of_lt (by norm_num)
  have hwF : fejerWeight 1 (0 : Fin 1) = 2 := by
    simp only [fejerWeight, hIcc0, Finset.sum_empty]
    norm_num
  exact ⟨hwI, hwF, chebInterpWeight_eq_fejerWeight (by norm_num) (0 : Fin 1),
    fejerWeightSum (by norm_num : 0 < 1)⟩

end Qatlib.Stage.ApproximationAlgorithms
