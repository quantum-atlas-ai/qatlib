/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Variance.Measured
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed real observations for generalized Max-XOR

Each sampled coefficient can have its own finite law. Repeated
supports and unequal clause sizes are allowed. The deterministic
constant part of the objective cancels from the improvement.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Generalized

open Readout Dependence PredicateFour.Typicality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype P] {m : ℕ} (A : Drive V P m)

/-- Total variance when the coefficients have mean zero. -/
def mass := ∑ i, A.second i

/-- Absolute bound on the original unnormalized sum of signed terms. -/
theorem cap (hb : A.bounded) (ω : Fin m → P) (z : V → Bool) : A.cost ω z ≤ m := by
  have h (i : Fin m) : A.amplitude i (ω i) * charFun (A.support i) z ≤ 1 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,Walsh.abs_char,mul_one]
    exact (hb _ _).trans (by norm_num)
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans_eq (by simp)

variable [Fintype V] [DecidableEq V] (β γ : ℝ)

/-- Contribution of one measured term, keeping the sampled
real amplitude inside the observable. -/
def observed (i : Fin m) (ω : Fin m → P) :=
  A.amplitude i (ω i) * born (A.cost ω) β γ (charFun (A.support i))

/-- The physical mean of the centered score at one instance. -/
def value (ω : Fin m → P) := born (A.cost ω) β γ (A.cost ω)

/-- Decomposition of the full real-valued readout. -/
theorem value_sum (ω : Fin m → P) :
    value A β γ ω = ∑ i, observed A β γ i ω := by
  change (∑ z, Readout.law (A.cost ω) β γ z *
    ∑ i, A.amplitude i (ω i) * charFun (A.support i) z) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [observed,born,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _

/-- A signed term, in expectation under the circuit, is still bounded. -/
theorem observed_unit (hb : A.bounded) (i : Fin m) (ω : Fin m → P) :
    |observed A β γ i ω| ≤ 1 := by
  have hu : |born (A.cost ω) β γ (charFun (A.support i))| ≤ 1 := by
    unfold born
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    simp only [abs_mul,Walsh.abs_char,mul_one,abs_of_nonneg (nonneg (A.cost ω) β γ _),total]
    exact le_rfl
  rw [observed,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans ((hb i _).trans (by norm_num))

/-- The measured terms are local functions of the independent
coefficient draw, at all physical angles. -/
theorem observed_uses (i : Fin m) :
    uses (labels A.support i) (observed A β γ i) := by
  intro ω ψ he
  rw [observed,observed,he i (Dependence.self _ (A.active i))]
  exact congrArg (_ * ·) (local_character A.support A (fun _ => Finset.Subset.refl _)
    β γ i (Finset.Subset.refl _) ω ψ he)

end Qatlib.Papers.QAOACSP16.MainResults.Generalized
