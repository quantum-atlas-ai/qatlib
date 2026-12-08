module

import Qatlib.Foundations.OperatorBounds.CubicRemainderNorm
import Qatlib.Foundations.OperatorBounds.RelativeGramLogBound
import Qatlib.Foundations.OperatorBounds.ProjectionQuadraticShift
import Qatlib.Foundations.OperatorBounds.RelativeProductError
import Qatlib.Concepts.LocalSumBounds.FiniteShellSums
import Qatlib.Concepts.LocalSumBounds.SymmetricIncidenceCommutatorBudget

/-! # Public consumers of relative error and local summation bounds -/

set_option warningAsError true

open Qatlib.Foundations.OperatorBounds Qatlib.Concepts.LocalSumBounds
open scoped BigOperators ComplexOrder

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R Q : E) (ω mass err : ℝ) (hmass : mass ≤ ‖Q‖)
    (hjet : ‖R - ((ω ^ 3 : ℝ) : ℂ) • Q‖ ≤ err) :
    mass * |ω| ^ 3 - err ≤ ‖R‖ :=
  cubic_norm_lower_of_jet R Q ω mass err hmass hjet

example {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {G G₀ : A} {a : ℝ} (ha : 0 ≤ a)
    (hG₀ : IsStrictlyPositive G₀)
    (hl : Real.exp (-a) • G₀ ≤ G) (hu : G ≤ Real.exp a • G₀) :
    ‖CFC.log G - CFC.log G₀‖ ≤ a :=
  log_sub_log_norm_le_of_smul_le ha hG₀ hl hu

example {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A]
    (P W : A) (r : ℝ) (hr : 0 < r)
    (hPstar : star P = P) (hP : P * P = P) (hW : P * W = W) :
    0 ≤ r ^ 2 • P + W + star W + algebraMap ℝ A ((‖W‖ / r) ^ 2) :=
  nonneg_gap_add_cross_of_projection P W r hr hPstar hP hW

example {A : Type*} [NormedRing A]
    (F S D Fi Si Di H Hi F' S' D' : A)
    (hS : S * Si = 1) (hD : D * Di = 1) (hHeat : Hi * H = 1) :
    ‖(F' * S' * D' - F * S * D) * (Di * Si * Fi)‖ ≤
      ‖F' - F‖ * ‖Fi‖ +
        ‖F'‖ * ((‖(S' - S) * Hi‖ + ‖S' * Hi‖ * ‖H * (D' * Di - 1) * Hi‖) *
          ‖H * Si‖) * ‖Fi‖ :=
  norm_leftRelative_mul_three_le F S D Fi Si Di H Hi F' S' D' hS hD hHeat

example {E : Type*} [NormedAddCommGroup E]
    (s : Finset ℕ) (shell : ℕ → E) (A q : ℝ)
    (hA : 0 ≤ A) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hshell : ∀ j ∈ s, ‖shell j‖ ≤ A * q ^ j) :
    ‖∑ j ∈ s, shell j‖ ≤ A * (1 - q)⁻¹ :=
  geometric_shell_norm_sum_le s shell A q hA hq₀ hq₁ hshell

example {A ι : Type*} [NormedRing A]
    (s : Finset ι) (B : ι → A) (q : ι → ι → ℝ)
    (hq : ∀ i j, 0 ≤ q i j)
    (hsym : ∀ i j, q i j = q j i)
    (hcomm : ∀ i j, q i j < 1 → Commute (B i) (B j)) :
    (∑ j ∈ s, ∑ i ∈ s, ∑ k ∈ s, ‖⁅B i, ⁅B j, B k⁆⁆‖) ≤
      8 * ∑ j ∈ s, ‖B j‖ * (∑ i ∈ s, q j i * ‖B i‖) ^ 2 :=
  norm_nested_sum_le_of_overlap_rows s B q hq hsym hcomm
