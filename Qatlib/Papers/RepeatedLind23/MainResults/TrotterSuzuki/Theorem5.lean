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
# Conditional multiplication of a higher-order repetition budget

Theorem 5 and Eq. (56) appear on page 15 of arXiv:2312.05371v1.
Equation (57) starts the error split. The proof cites [32] after
Eq. (58). The legacy repetition premise below has different exponents
from Eq. (62).

`ProductFormula.evenDisplay` records the printed Eq. (56) expression.
`ProductFormula.suzuki_run` constructs the full implementation with
integer repetitions and explicit error control.
-/

set_option autoImplicit false
noncomputable section

open Matrix Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.RepeatedLind23.MainResults
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder Kronecker

namespace Qatlib.Papers.RepeatedLind23.MainResults.TrotterSuzuki

/-- Multiply a supplied upper bound on the repetition count by the
stage and term counts in the original scalar model. -/
theorem theorem5_higher_order_trotter_cost
    {m : ℕ} (hm : 0 < m) (α0 αI ω : Fin m → ℝ) (ν : ℕ) (t ε : ℝ) (k l : ℕ)
    (qTS r : ℝ) (hl : 0 ≤ (l : ℝ))
    (hq : qTS = (l : ℝ) * (suzukiStages k : ℝ) * r)
    (hr : r ≤ (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun n => highOrderTrotterSteps (α0 n) (αI n) (ω n) m ν t ε k)) :
    qTS ≤ highOrderTrotterGates hm α0 αI ω ν t ε k l := by
  rw [hq, highOrderTrotterGates]
  exact mul_le_mul_of_nonneg_left hr (mul_nonneg hl (by positivity))

/-- The same conditional multiplication with the explicit witness `C = 1`. -/
theorem theorem5_higher_order_trotter_cost_O
    {m : ℕ} (hm : 0 < m) (α0 αI ω : Fin m → ℝ) (ν : ℕ) (t ε : ℝ) (k l : ℕ)
    (qTS r : ℝ) (hl : 0 ≤ (l : ℝ))
    (hq : qTS = (l : ℝ) * (suzukiStages k : ℝ) * r)
    (hr : r ≤ (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun n => highOrderTrotterSteps (α0 n) (αI n) (ω n) m ν t ε k)) :
    ∃ C : ℝ, 0 < C ∧ qTS ≤ C * highOrderTrotterGates hm α0 αI ω ν t ε k l :=
  ⟨1, one_pos,
    by simpa using theorem5_higher_order_trotter_cost hm α0 αI ω ν t ε k l qTS r hl hq hr⟩

end Qatlib.Papers.RepeatedLind23.MainResults.TrotterSuzuki
