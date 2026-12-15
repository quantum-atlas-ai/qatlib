/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.Kernel.NearExponentialLchsKernel

@[expose] public section

/-!
# Composite Gauss coefficient-mass specification

`Lemma12CoefficientMass` specifies an upper bound for the sum of the norms of the composite LCHS
coefficients. It assumes positive rule weights and polynomial exactness, and separates the
kernel integral budget from a cell-width correction. See [AnChildsLin2026] for the mathematical
setting.

## Main statements

* `Lemma12CoefficientMass`: The coefficient-mass specification for positive polynomial-exact
  composite Gauss rules, with bound `exp(1)^2 / Real.pi * (1 + 1 / (β * (1 - β)))` plus the
  stated cell-width correction, corresponding to [An, Childs, and Lin, Lemma
  12][AnChildsLin2026].

## References

* [An, Childs, and Lin, 2026][AnChildsLin2026]
-/

set_option backward.isDefEq.respectTransparency false

open Qatlib.Concepts.LchsSimulation.Kernel

set_option autoImplicit false

namespace Qatlib.Concepts.LchsSimulation.Quadrature

open MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- The coefficient-mass specification for positive polynomial-exact composite Gauss rules, with
bound `exp(1)^2 / Real.pi * (1 + 1 / (β * (1 - β)))` plus the stated cell-width correction,
corresponding to [An, Childs, and Lin, Lemma 12][AnChildsLin2026]. -/
def Lemma12CoefficientMass : Prop :=
  ∀ (β : ℝ) (K Q M : ℕ) (node weight : Fin Q → ℝ),
    0 < β → β < 1 → 1 ≤ K → 1 ≤ Q → 1 ≤ M →
    (∀ q, 0 < weight q) →
    (∀ p : Polynomial ℝ, p.natDegree ≤ 2 * Q - 1 →
      ∫ x in (-1 : ℝ)..1, p.eval x = ∑ q, weight q * p.eval (node q)) →
    let h : ℝ := (2 * K : ℝ) / M
    let nodeAt : Fin M → Fin Q → ℝ :=
      fun m q => (-K : ℝ) + h * ((m : ℝ) + (node q + 1) / 2)
    (∑ m : Fin M, ∑ q : Fin Q,
        ‖(h / 2) * weight q * highKernelG β (nodeAt m q)‖) ≤
      (Real.exp 1) ^ 2 / Real.pi * (1 + 1 / (β * (1 - β))) +
        (2 * (K : ℝ)) / (3 * highKernelC β) * (16 * h) ^ (2 * Q)

end Qatlib.Concepts.LchsSimulation.Quadrature
