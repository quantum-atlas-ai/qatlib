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
# Conditional multiplication of a first-order repetition budget

Theorem 6 on page 16 of arXiv:2312.05371v1 displays positive powers of
`ν` in Eq. (63). The final sentence of the proof mentions multiplying
by a term count. The display itself has no such factor. The functions
below retain their original inverse powers and explicit term count.

`ProductFormula.firstDisplay` records Eq. (63) and
`ProductFormula.lie_charge` bounds the rounded charge of the implemented
word using that expression.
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

/-- Legacy term-count multiplier applied to the largest first-order bracket. -/
def firstOrderTrotterGateBound {m : ℕ} (hm : 0 < m)
    (commHI commEI : Fin m → ℝ) (commH0 : ℝ) (t ε ν : ℝ) (l : ℕ) : ℝ :=
  (l : ℝ) * (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (fun n => firstOrderTrotterBracket (commHI n) (commEI n) commH0 t ε ν (m : ℝ))

/-- Conditional scalar bound given the original repetition premise. -/
theorem theorem6_trotterization_cost
    {m : ℕ} (hm : 0 < m) (commHI commEI : Fin m → ℝ) (commH0 : ℝ)
    (t ε ν : ℝ) (l : ℕ) (qTS r : ℝ) (hl : 0 ≤ (l : ℝ))
    (hq : qTS = (l : ℝ) * r)
    (hr : r ≤ (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun n => firstOrderTrotterBracket (commHI n) (commEI n) commH0 t ε ν (m : ℝ))) :
    qTS ≤ firstOrderTrotterGateBound hm commHI commEI commH0 t ε ν l := by
  rw [hq, firstOrderTrotterGateBound]
  exact mul_le_mul_of_nonneg_left hr hl

/-- The same multiplication with the explicit witness `C = 1`. -/
theorem theorem6_trotterization_cost_O
    {m : ℕ} (hm : 0 < m) (commHI commEI : Fin m → ℝ) (commH0 : ℝ)
    (t ε ν : ℝ) (l : ℕ) (qTS r : ℝ) (hl : 0 ≤ (l : ℝ))
    (hq : qTS = (l : ℝ) * r)
    (hr : r ≤ (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun n => firstOrderTrotterBracket (commHI n) (commEI n) commH0 t ε ν (m : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ qTS ≤ C * firstOrderTrotterGateBound hm commHI commEI commH0 t ε ν l :=
  ⟨1, one_pos,
    by simpa using theorem6_trotterization_cost hm commHI commEI commH0 t ε ν l qTS r hl hq hr⟩

end Qatlib.Papers.RepeatedLind23.MainResults.TrotterSuzuki
